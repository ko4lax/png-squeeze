// png-squeeze: rewrite each screenshot as the smallest PNG that decodes to exactly the same pixels.
// Colour-type reduction (palette / grey / grey+alpha / RGB / RGBA, tRNS key where one value is transparent),
// per-row filter search (fewest byte pairs, minimum sum, fixed filters, per-row brute force) and zlib level 9.
import { readdirSync, readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, constants } from 'node:zlib';
import { decodePng, pngOf, ihdrOf, filterRow, signedSum } from './png.mjs';
import { deflateOptimal } from './deflate.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const Z = (raw, level, memLevel, strategy) => deflateSync(raw, { level, memLevel, strategy });

// One filtered stream. `choice` is a filter type (0-4), 'minsum', 'pairs' (fewest distinct byte pairs a row) or
// 'brute' (each row's five filters compressed after the 32 KiB before it, the smallest kept).
function filtered(samples, w, h, bpp, choice) {
  const stride = w * bpp;
  const raw = new Uint8Array(h * (stride + 1));
  if (typeof choice === 'number') {
    const row = new Uint8Array(stride);
    for (let y = 0; y < h; y++) {
      const cur = samples.subarray(y * stride, (y + 1) * stride);
      const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
      raw[y * (stride + 1)] = choice;
      filterRow(choice, cur, prev, bpp, row);
      raw.set(row, y * (stride + 1) + 1);
    }
    return raw;
  }
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride + 1));
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < h; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    const before = raw.subarray(Math.max(0, at - 32768), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      const o = trial[t];
      o[0] = t;
      filterRow(t, cur, prev, bpp, o.subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(o.subarray(1));
      else if (choice === 'pairs') {
        stamp++;
        cost = 0;
        for (let i = 1; i <= stride; i++) {
          const p = (o[i - 1] << 8) | o[i];
          if (seen[p] !== stamp) { seen[p] = stamp; cost++; }
        }
      } else {
        const opts = { level: 4, memLevel: 9 };
        if (before.length > 0) opts.dictionary = before;
        cost = deflateSync(o, opts).length;
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type;
    raw.set(trial[type].subarray(1), at + 1);
  }
  return raw;
}

function plan(rgba, w, h) {
  const n = w * h;
  const counts = new Map();
  let opaque = true, grey = true;
  for (let i = 0; i < rgba.length; i += 4) {
    const r = rgba[i], g = rgba[i + 1], b = rgba[i + 2], a = rgba[i + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (counts.size <= 256) {
      const k = r * 16777216 + g * 65536 + b * 256 + a;
      counts.set(k, (counts.get(k) ?? 0) + 1);
    }
  }
  const out = [];
  if (counts.size <= 256) {
    const colours = [...counts].map(([k, count]) => [k >>> 24, (k >>> 16) & 255, (k >>> 8) & 255, k & 255, count]);
    const lum = (c) => 299 * c[0] + 587 * c[1] + 114 * c[2];
    for (const order of ['count', 'key', 'luminance']) {
      const list = [...colours].sort((x, y) => {
        if (order === 'key') {
          const ta = x[3] === 255 ? 1 : 0, tb = y[3] === 255 ? 1 : 0;
          if (ta !== tb) return ta - tb;
          if (ta === 0 && x[3] !== y[3]) return x[3] - y[3];
        } else if (order === 'luminance') return lum(x) - lum(y);
        return y[4] - x[4] || x[0] - y[0] || x[1] - y[1] || x[2] - y[2] || x[3] - y[3];
      });
      const index = new Map(list.map((c, i) => [c[0] * 16777216 + c[1] * 65536 + c[2] * 256 + c[3], i]));
      const samples = new Uint8Array(n);
      for (let i = 0, p = 0; i < rgba.length; i += 4, p++) samples[p] = index.get(rgba[i] * 16777216 + rgba[i + 1] * 65536 + rgba[i + 2] * 256 + rgba[i + 3]);
      const plte = new Uint8Array(list.length * 3);
      let lastAlpha = -1;
      list.forEach((c, i) => {
        plte[i * 3] = c[0]; plte[i * 3 + 1] = c[1]; plte[i * 3 + 2] = c[2];
        if (c[3] !== 255) lastAlpha = i;
      });
      const trns = lastAlpha < 0 ? null : Uint8Array.from(list.slice(0, lastAlpha + 1), (c) => c[3]);
      out.push({ ct: 3, bpp: 1, samples, plte, trns });
    }
    // a palette of a colour image holds it in a third of RGB's bytes; only a grey image may still do better as grey
    if (!grey) return out;
  }
  // One key colour transparent (tRNS): every pixel opaque, or fully transparent at one value no opaque pixel uses.
  const keyOf = (ch) => {
    if (opaque) return null;
    let key = -1;
    for (let i = 0; i < rgba.length; i += 4) {
      if (rgba[i + 3] === 255) continue;
      if (rgba[i + 3] !== 0) return null;
      let v = 0;
      for (let k = 0; k < ch; k++) v = (v << 8) | rgba[i + k];
      if (key < 0) key = v;
      else if (key !== v) return null;
    }
    if (key < 0) return null;
    for (let i = 0; i < rgba.length; i += 4) {
      if (rgba[i + 3] !== 255) continue;
      let v = 0;
      for (let k = 0; k < ch; k++) v = (v << 8) | rgba[i + k];
      if (v === key) return null;
    }
    return key;
  };
  const greyKey = grey ? keyOf(1) : null;
  const rgbKey = keyOf(3);
  if (grey) {
    const s = new Uint8Array(n * (opaque ? 1 : 2));
    for (let i = 0, p = 0; i < rgba.length; i += 4) {
      s[p++] = rgba[i];
      if (!opaque) s[p++] = rgba[i + 3];
    }
    out.push({ ct: opaque ? 0 : 4, bpp: opaque ? 1 : 2, samples: s, plte: null, trns: null });
    if (greyKey !== null) {
      const k = new Uint8Array(n);
      for (let i = 0, p = 0; i < rgba.length; i += 4) k[p++] = rgba[i];
      out.push({ ct: 0, bpp: 1, samples: k, plte: null, trns: Uint8Array.of(0, greyKey) });
    }
  } else if (rgbKey !== null) {
    const s = new Uint8Array(n * 3);
    for (let i = 0, p = 0; i < rgba.length; i += 4) { s[p++] = rgba[i]; s[p++] = rgba[i + 1]; s[p++] = rgba[i + 2]; }
    out.push({ ct: 2, bpp: 3, samples: s, plte: null, trns: Uint8Array.of(0, rgbKey >> 16, 0, (rgbKey >> 8) & 255, 0, rgbKey & 255) });
  } else if (!opaque) {
    out.push({ ct: 6, bpp: 4, samples: rgba, plte: null, trns: null });
  } else {
    const s = new Uint8Array(n * 3);
    for (let i = 0, p = 0; i < rgba.length; i += 4) { s[p++] = rgba[i]; s[p++] = rgba[i + 1]; s[p++] = rgba[i + 2]; }
    out.push({ ct: 2, bpp: 3, samples: s, plte: null, trns: null });
  }
  return out;
}

function pngFor(c, idat) {
  const chunks = [['IHDR', ihdrOf(c.w, c.h, c.ct)]];
  if (c.plte) chunks.push(['PLTE', c.plte]);
  if (c.trns) chunks.push(['tRNS', c.trns]);
  chunks.push(['IDAT', idat], ['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// The filtered forms of one colour type worth a level 9 run each.
function formsOf(c, w, h) {
  c.w = w; c.h = h;
  const choices = c.ct === 3 ? [0, 'pairs'] : c.ct === 2 || c.ct === 6 ? [0, 'pairs', 4] : ['pairs', 0, 2, 'brute'];
  return choices.map((choice) => ({ c, raw: filtered(c.samples, w, h, c.bpp, choice) }));
}

function encode(rgba, w, h) {
  let best = null;
  let bestForm = null;
  const keep = (png, c, raw) => {
    if (!best || png.length < best.length) { best = png; bestForm = { c, raw }; }
  };
  for (const c of plan(rgba, w, h)) {
    for (const t of formsOf(c, w, h)) keep(pngFor(c, Z(t.raw, 9, 8, 0)), c, t.raw);
  }
  // the strongest form again on the other zlib setting, then a shortest-path parse of it
  const { c, raw } = bestForm;
  keep(pngFor(c, Z(raw, 9, 8, 1)), c, raw);
  keep(pngFor(c, Z(raw, 9, 9, 0)), c, raw);
  if (raw.length <= 4 * 1024 * 1024) {
    const maxChain = raw.length <= 1.2e6 ? 192 : 96;
    try {
      const idat = deflateOptimal(raw, { iterations: 2, maxChain, lenCap: 32 });
      const back = decodePng(pngFor(c, idat), { width: w, height: h });
      if (back.ok && back.rgba.length === rgba.length && back.rgba.every((v, i) => v === rgba[i])) keep(pngFor(c, idat), c, raw);
    } catch {
      // a parse that cannot be emitted leaves the zlib answer standing
    }
  }
  return best;
}

for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  if (!image.ok) throw new Error(`${id}/image.png: ${image.why}`);
  mkdirSync(join(O, id), { recursive: true });
  const png = encode(image.rgba, image.width, image.height);
  const back = decodePng(png, { width: image.width, height: image.height });
  if (!back.ok) throw new Error(`${id}: my own PNG does not decode: ${back.why}`);
  if (back.rgba.length !== image.rgba.length || back.rgba.some((v, i) => v !== image.rgba[i])) throw new Error(`${id}: roundtrip differs`);
  writeFileSync(join(O, id, 'image.png'), png);
}
