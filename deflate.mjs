// Optimal-parse deflate (zopfli's idea, smaller): LZ77 over hash chains, a shortest-path parse under a Huffman cost
// model refined by iterating, dynamic Huffman blocks with 15-bit-limited codes. Emits a zlib stream.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

const lenCode = new Uint16Array(259);
const lenExtra = new Uint8Array(259);
for (let k = 0; k < LEN_BASE.length; k++) {
  const to = k + 1 < LEN_BASE.length ? LEN_BASE[k + 1] - 1 : 258;
  for (let l = LEN_BASE[k]; l <= to; l++) { lenCode[l] = 257 + k; lenExtra[l] = LEN_EXTRA[k]; }
}
const distCodeOf = new Uint8Array(32769);
const distExtraOf = new Uint8Array(32769);
for (let k = 0; k < DIST_BASE.length; k++) {
  const to = k + 1 < DIST_BASE.length ? DIST_BASE[k + 1] - 1 : 32768;
  for (let d = DIST_BASE[k]; d <= to; d++) { distCodeOf[d] = k; distExtraOf[d] = DIST_EXTRA[k]; }
}

function adler32(buf) {
  let a = 1, b = 0;
  for (let i = 0; i < buf.length;) {
    const end = Math.min(buf.length, i + 5552);
    for (; i < end; i++) { a += buf[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// Huffman code lengths from frequencies, length-limited. Leaves are taken least frequent first, so the repair loop
// below hands the longest codes to the rarest symbols.
function codeLengths(freqs, maxBits) {
  const lengths = new Uint8Array(freqs.length);
  const syms = [];
  for (let s = 0; s < freqs.length; s++) if (freqs[s] > 0) syms.push(s);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  syms.sort((a, b) => freqs[a] - freqs[b] || a - b);

  // two-queue Huffman: leaves already sorted, internal nodes come out in order
  const nodes = []; // [freq, kind, a, b]
  for (const s of syms) nodes.push([freqs[s], 0, s, -1]);
  const parent = new Int32Array(freqs.length + syms.length).fill(-1);
  let li = 0;
  let ii = syms.length;
  const weight = [];
  for (let i = 0; i < syms.length; i++) weight.push(nodes[i][0]);
  for (let k = 0; k < syms.length - 1; k++) {
    const pick = () => {
      if (li < syms.length && (ii >= weight.length || weight[li] <= weight[ii])) return li++;
      return ii++;
    };
    const a = pick(), b = pick();
    weight.push(weight[a] + weight[b]);
    nodes.push([weight[weight.length - 1], 1, a, b]);
  }
  const depth = new Uint8Array(nodes.length);
  const stack = [0, nodes.length - 1]; // depth then node
  const visit = [];
  while (stack.length) {
    const node = stack.pop(); const d = stack.pop();
    if (node < syms.length) { visit.push([node, d]); continue; }
    stack.push(d + 1, nodes[node][2], d + 1, nodes[node][3]);
  }
  for (const [leaf, d] of visit) lengths[nodes[leaf][2]] = d;

  const count = new Int32Array(maxBits + 1);
  let overflow = 0;
  for (const s of syms) {
    const d = lengths[s];
    if (d > maxBits) overflow++;
    count[Math.min(d, maxBits)]++;
  }
  while (overflow > 0) {
    let bits = maxBits - 1;
    while (count[bits] === 0) bits--;
    count[bits]--;
    count[bits + 1] += 2;
    count[maxBits]--;
    overflow -= 2;
  }
  // hand the lengths out again, longest to the rarest
  let at = 0;
  for (let bits = maxBits; bits >= 1; bits--) {
    for (let k = 0; k < count[bits]; k++) lengths[syms[at++]] = bits;
  }
  return lengths;
}

function canonicalCodes(lengths) {
  const maxBits = 15;
  const count = new Int32Array(maxBits + 1);
  for (const l of lengths) if (l) count[l]++;
  const next = new Int32Array(maxBits + 2);
  let code = 0;
  for (let bits = 1; bits <= maxBits; bits++) {
    code = (code + count[bits - 1]) << 1;
    next[bits] = code;
  }
  const codes = new Uint16Array(lengths.length);
  for (let s = 0; s < lengths.length; s++) if (lengths[s]) codes[s] = next[lengths[s]]++;
  return codes;
}

class BitWriter {
  constructor(size) { this.buf = new Uint8Array(size); this.pos = 0; this.bits = 0; this.n = 0; }
  bit(b) { this.bits |= b << this.n; if (++this.n === 8) { this.buf[this.pos++] = this.bits; this.bits = 0; this.n = 0; } }
  write(value, count) { for (let i = 0; i < count; i++) this.bit((value >>> i) & 1); }
  code(value, len) { for (let i = len - 1; i >= 0; i--) this.bit((value >>> i) & 1); }
  done() { if (this.n > 0) { this.buf[this.pos++] = this.bits; this.bits = 0; this.n = 0; } return this.buf.subarray(0, this.pos); }
}

function writeBlock(w, ops, final) {
  // ops: flat triples (len << 16 | dist) with len 0 for a literal whose byte is in the low 8 bits
  const litFreq = new Int32Array(286);
  const distFreq = new Int32Array(30);
  for (const op of ops) {
    if (op >>> 16 === 0) litFreq[op & 255]++;
    else { litFreq[lenCode[op >>> 16]]++; distFreq[distCodeOf[op & 0xffff]]++; }
  }
  litFreq[256] = 1;
  if (distFreq.every((f) => f === 0)) distFreq[0] = 1;
  const litLen = codeLengths(litFreq, 15);
  const distLen = codeLengths(distFreq, 15);
  let hlit = 286; while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30; while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;

  // run-length the two length lists together, as the format wants
  const seq = [];
  const all = [...litLen.subarray(0, hlit), ...distLen.subarray(0, hdist)];
  for (let i = 0; i < all.length; i++) {
    const v = all[i];
    let run = 1;
    while (i + run < all.length && all[i + run] === v) run++;
    if (v === 0 && run >= 3) {
      let left = run;
      while (left >= 11) { const take = Math.min(138, left); seq.push([18, take - 11, 7]); left -= take; }
      if (left >= 3) { seq.push([17, left - 3, 3]); left = 0; }
      while (left-- > 0) seq.push([0, 0, 0]);
    } else if (v !== 0 && run >= 4) {
      seq.push([v, 0, 0]);
      let left = run - 1;
      while (left >= 3) { const take = Math.min(6, left); seq.push([16, take - 3, 2]); left -= take; }
      while (left-- > 0) seq.push([v, 0, 0]);
    } else {
      for (let k = 0; k < run; k++) seq.push([v, 0, 0]);
    }
    i += run - 1;
  }
  const clFreq = new Int32Array(19);
  for (const [sym] of seq) clFreq[sym]++;
  const clLen = codeLengths(clFreq, 7);
  const clCodes = canonicalCodes(clLen);
  let hclen = 19; while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;

  w.bit(final ? 1 : 0, 1);
  w.write(2, 2);
  w.write(hlit - 257, 5);
  w.write(hdist - 1, 5);
  w.write(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.write(clLen[CL_ORDER[i]], 3);
  for (const [sym, extra, extraBits] of seq) {
    w.code(clCodes[sym], clLen[sym]);
    if (extraBits) w.write(extra, extraBits);
  }
  const litCodes = canonicalCodes(litLen);
  const distCodes = canonicalCodes(distLen);
  for (const op of ops) {
    const len = op >>> 16;
    if (len === 0) { const b = op & 255; w.code(litCodes[b], litLen[b]); continue; }
    const lc = lenCode[len];
    w.code(litCodes[lc], litLen[lc]);
    if (lenExtra[len]) w.write(len - LEN_BASE[lc - 257], lenExtra[len]);
    const dist = op & 0xffff;
    const dc = distCodeOf[dist];
    w.code(distCodes[dc], distLen[dc]);
    if (distExtraOf[dist]) w.write(dist - DIST_BASE[dc], distExtraOf[dist]);
  }
  w.code(litCodes[256], litLen[256]);
}

export function deflateOptimal(data, opts = {}) {
  const LEN_CAP = opts.lenCap ?? 64;
  const n = data.length;
  const maxChain = opts.maxChain ?? 48;
  const iterations = opts.iterations ?? 2;
  const blockSize = opts.blockSize ?? 65536;
  const HASH_BITS = 15, HASH_SIZE = 1 << HASH_BITS, HASH_MASK = HASH_SIZE - 1;
  const head = new Int32Array(HASH_SIZE);
  const prev = new Int32Array(n);
  const cost = new Float64Array(n + 1);
  const fromLen = new Uint16Array(n + 1);
  const fromDist = new Uint16Array(n + 1);

  const litCost = new Float64Array(286);
  const distCost = new Float64Array(30);
  const initModel = () => {
    for (let i = 0; i < 256; i++) litCost[i] = 8;
    litCost[256] = 8;
    for (let l = 3; l <= 258; l++) litCost[lenCode[l]] = 7 + lenExtra[l];
    for (let d = 0; d < 30; d++) distCost[d] = 5 + DIST_EXTRA[d];
  };
  initModel();

  // per-length and per-distance bit costs, rebuilt with the model
  const lenCost = new Float64Array(259);
  const distBits = new Float64Array(32769);
  const refreshTables = () => {
    for (let l = 3; l <= 258; l++) lenCost[l] = litCost[lenCode[l]] + lenExtra[l];
    for (let d = 1; d <= 32768; d++) distBits[d] = distCost[distCodeOf[d]] + distExtraOf[d];
  };
  refreshTables();

  // one parse: matches from the hash chains, shortest path under the current cost model
  const foundLen = new Int32Array(300);
  const foundDist = new Int32Array(300);
  let chainNow = maxChain;
  const parse = () => {
    head.fill(-1);
    cost.fill(Infinity, 0, n + 1);
    cost[0] = 0;
    for (let i = 0; i < n; i++) {
      let chainStart = -1;
      if (i + 2 < n) {
        const h = ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & HASH_MASK;
        chainStart = head[h];
        prev[i] = chainStart;
        head[h] = i;
      }
      const ci = cost[i];
      if (ci === Infinity) continue;
      const litBits = ci + litCost[data[i]];
      if (litBits < cost[i + 1]) { cost[i + 1] = litBits; fromLen[i + 1] = 0; fromDist[i + 1] = 0; }
      if (i + 2 >= n) continue;
      const maxLen = n - i < 258 ? n - i : 258;
      const limit = i - 32768;
      let best = 2;
      let chain = chainNow;
      let nfound = 0;
      for (let j = chainStart; j > limit && j >= 0 && chain-- > 0; j = prev[j]) {
        if (best >= maxLen || data[j + best] !== data[i + best]) continue;
        let len = 0;
        while (len + 4 <= maxLen && data[j + len] === data[i + len] && data[j + len + 1] === data[i + len + 1] &&
               data[j + len + 2] === data[i + len + 2] && data[j + len + 3] === data[i + len + 3]) len += 4;
        while (len < maxLen && data[j + len] === data[i + len]) len++;
        if (len > best) {
          if (nfound < foundLen.length) { foundLen[nfound] = len; foundDist[nfound] = i - j; nfound++; }
          best = len;
          if (best >= maxLen) break;
        }
      }
      // relax every improving match over the lengths it newly covers
      for (let f = 0; f < nfound; f++) {
        const len = foundLen[f];
        const db = distBits[foundDist[f]];
        const floor = f === 0 ? 3 : foundLen[f - 1] + 1;
        const top = len < LEN_CAP ? len : LEN_CAP;
        for (let l = floor; l <= top; l++) {
          const c = ci + lenCost[l] + db;
          if (c < cost[i + l]) { cost[i + l] = c; fromLen[i + l] = l; fromDist[i + l] = foundDist[f]; }
        }
        // lengths past the cap are only worth taking at their full reach
        if (len > LEN_CAP) {
          const c = ci + lenCost[len] + db;
          if (c < cost[i + len]) { cost[i + len] = c; fromLen[i + len] = len; fromDist[i + len] = foundDist[f]; }
        }
      }
    }
  };

  const buildOps = () => {
    const ops = [];
    for (let i = n; i > 0;) {
      const len = fromLen[i];
      if (len === 0) { ops.push(data[i - 1]); i--; }
      else { ops.push((len << 16) | fromDist[i]); i -= len; }
    }
    return ops.reverse();
  };

  chainNow = maxChain < 32 ? maxChain : 32;
  parse();
  chainNow = maxChain;
  let ops = buildOps();
  for (let it = 1; it < iterations; it++) {
    // refit the cost model to what this parse actually costs
    const litFreq = new Int32Array(286);
    const distFreq = new Int32Array(30);
    for (const op of ops) {
      if (op >>> 16 === 0) litFreq[op & 255]++;
      else { litFreq[lenCode[op >>> 16]]++; distFreq[distCodeOf[op & 0xffff]]++; }
    }
    litFreq[256] = 1;
    if (distFreq.every((f) => f === 0)) distFreq[0] = 1;
    const ll = codeLengths(litFreq, 15);
    const dl = codeLengths(distFreq, 15);
    for (let s = 0; s < 286; s++) litCost[s] = ll[s] || 15;
    for (let s = 0; s < 30; s++) distCost[s] = dl[s] || 15;
    refreshTables();
    parse();
    ops = buildOps();
  }

  // emit in blocks, split at symbol boundaries near blockSize input bytes
  const w = new BitWriter(n + (n >> 8) + 4096);
  if (ops.length === 0) writeBlock(w, [], true);
  let block = [];
  let blockBytes = 0;
  const blocks = [];
  for (const op of ops) {
    block.push(op);
    blockBytes += (op >>> 16) || 1;
    if (blockBytes >= blockSize) { blocks.push(block); block = []; blockBytes = 0; }
  }
  if (block.length) blocks.push(block);
  blocks.forEach((b, i) => writeBlock(w, b, i === blocks.length - 1));
  const body = w.done();
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78; out[1] = 0xda;
  out.set(body, 2);
  new DataView(out.buffer).setUint32(2 + body.length, adler32(data));
  return out;
}
