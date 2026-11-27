// png-squeeze: rewrite each screenshot as the smallest PNG that decodes to exactly the same pixels.
// Colour-type reduction (palette / grey+alpha / RGB+tRNS / grey+tRNS), per-row filter search, zlib level 9.
import { readdirSync, readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, constants } from 'node:zlib';
import { decodePng, pngOf, ihdrOf, filterImage } from './png.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DUMP = process.env.MAKEFUN_DUMP ?? '';
const Z = (raw, level, strategy) => deflateSync(raw, { level, memLevel: 9, windowBits: 15, strategy });

function paletteCandidate(rgba, w, h, byFreq) {
  const counts = new Map();
  for (let i = 0; i < rgba.length; i += 4) {
    const k = (rgba[i] << 24 | rgba[i + 1] << 16 | rgba[i + 2] << 8 | rgba[i + 3]) >>> 0;
    counts.set(k, (counts.get(k) ?? 0) + 1);
  }
  if (counts.size > 256) return null;
  const keys = [...counts.keys()];
  if (byFreq) keys.sort((a, b) => counts.get(b) - counts.get(a));
  const index = new Map(keys.map((k, i) => [k, i]));
  const samples = new Uint8Array(w * h);
  for (let i = 0, p = 0; i < rgba.length; i += 4, p++) {
    samples[p] = index.get((rgba[i] << 24 | rgba[i + 1] << 16 | rgba[i + 2] << 8 | rgba[i + 3]) >>> 0);
  }
  const plte = new Uint8Array(keys.length * 3);
  let lastAlpha = -1;
  keys.forEach((k, i) => {
    plte[i * 3] = k >>> 24;
    plte[i * 3 + 1] = (k >>> 16) & 255;
    plte[i * 3 + 2] = (k >>> 8) & 255;
    if ((k & 255) !== 255) lastAlpha = i;
  });
  const trns = lastAlpha < 0 ? null : Uint8Array.from(keys.slice(0, lastAlpha + 1), (k) => k & 255);
  return { ct: 3, bpp: 1, samples, plte, trns };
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
      const k = (r << 24 | g << 16 | b << 8 | a) >>> 0;
      counts.set(k, (counts.get(k) ?? 0) + 1);
    }
  }
  const out = [];
  if (counts.size <= 256) {
    for (const byFreq of [true, false]) {
      const c = paletteCandidate(rgba, w, h, byFreq);
      if (c) out.push(c);
    }
  }
  // One key colour transparent (tRNS): every pixel is opaque, or fully transparent at one sample value.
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
    if (opaque) out.push({ ct: 0, bpp: 1, samples: s, plte: null, trns: null });
    else out.push({ ct: 4, bpp: 2, samples: s, plte: null, trns: null });
    if (greyKey !== null) {
      const k = new Uint8Array(n);
      for (let i = 0, p = 0; i < rgba.length; i += 4) k[p++] = rgba[i];
      out.push({ ct: 0, bpp: 1, samples: k, plte: null, trns: Uint8Array.of(0, greyKey) });
    }
  }
  if (rgbKey !== null) {
    const s = new Uint8Array(n * 3);
    for (let i = 0, p = 0; i < rgba.length; i += 4) { s[p++] = rgba[i]; s[p++] = rgba[i + 1]; s[p++] = rgba[i + 2]; }
    out.push({ ct: 2, bpp: 3, samples: s, plte: null, trns: Uint8Array.of(0, rgbKey >> 16, 0, (rgbKey >> 8) & 255, 0, rgbKey & 255) });
  }
  if (opaque) {
    const s = new Uint8Array(n * 3);
    for (let i = 0, p = 0; i < rgba.length; i += 4) { s[p++] = rgba[i]; s[p++] = rgba[i + 1]; s[p++] = rgba[i + 2]; }
    out.push({ ct: 2, bpp: 3, samples: s, plte: null, trns: null });
  }
  if (!opaque && !grey) out.push({ ct: 6, bpp: 4, samples: rgba, plte: null, trns: null });
  return out;
}

function pngFor(c, idat) {
  const chunks = [['IHDR', ihdrOf(c.w, c.h, c.ct)]];
  if (c.plte) chunks.push(['PLTE', c.plte]);
  if (c.trns) chunks.push(['tRNS', c.trns]);
  chunks.push(['IDAT', idat], ['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

function encode(image) {
  const { rgba, width: w, height: h } = image;
  // best two raw streams per candidate, then the six smallest overall: zlib-6 ranking is not comparable across colour types
  const byCandidate = new Map();
  for (const c of plan(rgba, w, h)) {
    c.w = w; c.h = h;
    const list = [];
    for (const choose of ['minsum', 0, 1, 2, 3, 4]) {
      const raw = filterImage(c.samples, w, h, c.bpp, choose);
      list.push({ c, choose, raw, size: Z(raw, 6, constants.Z_DEFAULT_STRATEGY).length });
    }
    list.sort((a, b) => a.size - b.size);
    byCandidate.set(c, list.slice(0, 2));
  }
  const raws = [...byCandidate.values()].flat().sort((a, b) => a.size - b.size).slice(0, 6);
  let best = null;
  for (const t of raws) {
    const strategies = [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED];
    if (t.c.bpp === 1) strategies.push(constants.Z_RLE);
    for (const strategy of strategies) {
      const png = pngFor(t.c, Z(t.raw, 9, strategy));
      if (!best || png.length < best.length) best = png;
      if (DUMP) writeFileSync(join(DUMP, `${image.id}-ct${t.c.ct}-${t.choose}-s${strategy}.raw`), t.raw);
    }
  }
  return best;
}

for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  if (!image.ok) throw new Error(`${id}/image.png: ${image.why}`);
  image.id = id;
  mkdirSync(join(O, id), { recursive: true });
  const png = encode(image);
  const back = decodePng(png, { width: image.width, height: image.height });
  if (!back.ok) throw new Error(`${id}: my own PNG does not decode: ${back.why}`);
  if (back.rgba.length !== image.rgba.length || back.rgba.some((v, i) => v !== image.rgba[i])) throw new Error(`${id}: roundtrip differs`);
  writeFileSync(join(O, id, 'image.png'), png);
}
