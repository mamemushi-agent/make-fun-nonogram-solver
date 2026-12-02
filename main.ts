// Nonogram solver: exact line deduction by a finite-automaton DP over each
// row and column, iterated to a fixed point, then depth-first search with
// propagation at every node. Deterministic: fixed scan orders everywhere, no
// clocks, no randomness, so two runs write identical bytes.
//
// Input:  $MAKEFUN_INPUT_DIR/<id>/puzzle.txt — "<width> <height>", then the
//         row clues top to bottom, then the column clues left to right; an
//         empty line's clue is written "0".
// Output: $MAKEFUN_OUTPUT_DIR/<id>/solution.txt — one line per row, '#' for a
//         filled cell and '.' for an empty one.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Line automaton.
//
// For one line with block lengths `clue`, a state describes where the scan
// stands just before a cell:
//   (j, 0)  j blocks are complete and the previous cell was empty (or start)
//   (j, -1) block j-1 ended on the previous cell, so this cell must be empty
//   (j, r)  inside block j with r cells of it still to place, this cell first
// States are numbered once per line; onEmpty/onFill give the next state or -1.
// ---------------------------------------------------------------------------
function buildLine(clue) {
  const m = clue.length;
  const ids = new Map();
  const states = [];
  const id = (j, r) => {
    const key = j * 1024 + (r + 1);
    let v = ids.get(key);
    if (v === undefined) {
      v = states.length;
      ids.set(key, v);
      states.push([j, r]);
    }
    return v;
  };
  for (let j = 0; j <= m; j++) {
    id(j, 0);
    id(j, -1);
    if (j < m) for (let r = 1; r < clue[j]; r++) id(j, r);
  }
  const S = states.length;
  const onEmpty = new Int32Array(S).fill(-1);
  const onFill = new Int32Array(S).fill(-1);
  for (let s = 0; s < S; s++) {
    const [j, r] = states[s];
    if (r === -1) {
      onEmpty[s] = id(j, 0);
    } else if (r === 0) {
      onEmpty[s] = id(j, 0);
      if (j < m) onFill[s] = clue[j] === 1 ? id(j + 1, -1) : id(j, clue[j] - 1);
    } else {
      onFill[s] = r === 1 ? id(j + 1, -1) : id(j, r - 1);
    }
  }
  return {
    clue,
    start: id(0, 0),
    accept: [id(m, 0), id(m, -1)],
    onEmpty,
    onFill,
    count: S,
  };
}

// Scratch buffers for the forward/backward sweeps, grown to the largest line.
let scratchF = new Uint8Array(0);
let scratchB = new Uint8Array(0);

// Deduce one line in place. `line` is an Int8Array of UNKNOWN/FILLED/EMPTY.
// Returns false on contradiction; otherwise writes every forced cell and
// returns true. `changed` (an array) collects the indices that were set.
function deduceLine(L, line, changed) {
  const n = line.length;
  const S = L.count;
  const need = (n + 1) * S;
  if (scratchF.length < need) {
    scratchF = new Uint8Array(need);
    scratchB = new Uint8Array(need);
  }
  const F = scratchF;
  const B = scratchB;
  F.fill(0, 0, need);
  B.fill(0, 0, need);
  F[L.start] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * S;
    const next = base + S;
    const v = line[i];
    for (let s = 0; s < S; s++) {
      if (!F[base + s]) continue;
      if (v !== FILLED) {
        const t = L.onEmpty[s];
        if (t >= 0) F[next + t] = 1;
      }
      if (v !== EMPTY) {
        const t = L.onFill[s];
        if (t >= 0) F[next + t] = 1;
      }
    }
  }
  const last = n * S;
  for (const a of L.accept) B[last + a] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * S;
    const next = base + S;
    const v = line[i];
    for (let s = 0; s < S; s++) {
      if (v !== FILLED) {
        const t = L.onEmpty[s];
        if (t >= 0 && B[next + t]) { B[base + s] = 1; continue; }
      }
      if (v !== EMPTY) {
        const t = L.onFill[s];
        if (t >= 0 && B[next + t]) B[base + s] = 1;
      }
    }
  }
  if (!B[L.start]) return false; // no completion at all
  for (let i = 0; i < n; i++) {
    if (line[i] !== UNKNOWN) continue;
    const base = i * S;
    const next = base + S;
    let canFill = false;
    let canEmpty = false;
    for (let s = 0; s < S; s++) {
      if (!F[base + s] || !B[base + s]) continue;
      const tf = L.onFill[s];
      if (tf >= 0 && B[next + tf]) canFill = true;
      const te = L.onEmpty[s];
      if (te >= 0 && B[next + te]) canEmpty = true;
      if (canFill && canEmpty) break;
    }
    if (!canFill && !canEmpty) return false;
    if (canFill && !canEmpty) {
      line[i] = FILLED;
      changed.push(i);
    } else if (canEmpty && !canFill) {
      line[i] = EMPTY;
      changed.push(i);
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// Whole-puzzle propagation: keep a queue of lines touched by a change and
// re-deduce them until nothing moves. Line index: rows 0..H-1, then columns
// H..H+W-1. `seed` lists the lines to start from; the root call passes every
// line, a search step passes only the guessed cell's row and column (the
// parent grid is already a fixed point, so nothing else can move first).
// Returns 'solved' | 'stuck' | 'contradiction'.
// ---------------------------------------------------------------------------
function propagate(P, grid, seed) {
  const { W, H, rowLines, colLines } = P;
  const inQueue = new Uint8Array(H + W);
  const queue = [];
  for (const i of seed) {
    queue.push(i);
    inQueue[i] = 1;
  }
  const lineArr = new Int8Array(Math.max(W, H));
  const changed = [];
  let head = 0;
  while (head < queue.length) {
    const li = queue[head++];
    inQueue[li] = 0;
    changed.length = 0;
    if (li < H) {
      const y = li;
      for (let x = 0; x < W; x++) lineArr[x] = grid[y * W + x];
      if (!deduceLine(rowLines[y], lineArr.subarray(0, W), changed)) return 'contradiction';
      for (const x of changed) {
        grid[y * W + x] = lineArr[x];
        const c = H + x;
        if (!inQueue[c]) { queue.push(c); inQueue[c] = 1; }
      }
    } else {
      const x = li - H;
      for (let y = 0; y < H; y++) lineArr[y] = grid[y * W + x];
      if (!deduceLine(colLines[x], lineArr.subarray(0, H), changed)) return 'contradiction';
      for (const y of changed) {
        grid[y * W + x] = lineArr[y];
        if (!inQueue[y]) { queue.push(y); inQueue[y] = 1; }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

// ---------------------------------------------------------------------------
// Probability-guided search. The automaton DP also counts placements: a
// forward and a backward pass with the same transitions give, for every cell
// of a line, the share of the line's completions (consistent with its known
// cells) in which the cell is filled. When propagation stalls, take the row
// or column with the fewest unknowns, and branch on its most lopsided cell —
// the one whose filled share is farthest from one half — trying the majority
// value first. On these planted-random puzzles that dives almost straight at
// a solution instead of wandering. All scans are in fixed order and the
// counts are plain doubles, so the search is deterministic; a fixed node
// budget bounds the worst case.
// ---------------------------------------------------------------------------
const NODE_BUDGET = 200000;

function lineProbs(L, line) {
  const n = line.length;
  const S = L.count;
  const f = new Float64Array((n + 1) * S);
  const b = new Float64Array((n + 1) * S);
  f[L.start] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * S;
    const next = base + S;
    const v = line[i];
    for (let s = 0; s < S; s++) {
      const w = f[base + s];
      if (w === 0) continue;
      if (v !== FILLED) {
        const t = L.onEmpty[s];
        if (t >= 0) f[next + t] += w;
      }
      if (v !== EMPTY) {
        const t = L.onFill[s];
        if (t >= 0) f[next + t] += w;
      }
    }
  }
  const last = n * S;
  for (const a of L.accept) b[last + a] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * S;
    const next = base + S;
    const v = line[i];
    for (let s = 0; s < S; s++) {
      let w = 0;
      if (v !== FILLED) {
        const t = L.onEmpty[s];
        if (t >= 0) w += b[next + t];
      }
      if (v !== EMPTY) {
        const t = L.onFill[s];
        if (t >= 0) w += b[next + t];
      }
      b[base + s] = w;
    }
  }
  const probs = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    const base = i * S;
    const next = base + S;
    let fw = 0;
    let ew = 0;
    for (let s = 0; s < S; s++) {
      const w = f[base + s];
      if (w === 0) continue;
      const tf = L.onFill[s];
      if (tf >= 0) fw += w * b[next + tf];
      const te = L.onEmpty[s];
      if (te >= 0) ew += w * b[next + te];
    }
    probs[i] = fw + ew > 0 ? fw / (fw + ew) : 0.5;
  }
  return probs;
}

function search(P, grid, budget, seed) {
  const st = propagate(P, grid, seed);
  if (st === 'contradiction') return null;
  if (st === 'solved') return grid;
  if (budget.left <= 0) return null;
  const { W, H, rowLines, colLines } = P;

  // The line (row or column) with the fewest unknowns; rows win ties.
  let bestLine = -1;
  let bestUnknowns = Infinity;
  const lineArr = new Int8Array(Math.max(W, H));
  for (let y = 0; y < H; y++) {
    let u = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) u++;
    if (u > 0 && u < bestUnknowns) {
      bestUnknowns = u;
      bestLine = y;
    }
  }
  for (let x = 0; x < W; x++) {
    let u = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) u++;
    if (u > 0 && u < bestUnknowns) {
      bestUnknowns = u;
      bestLine = H + x;
    }
  }

  let cell = -1;
  let cellP = 0.5;
  let bestDev = -1;
  if (bestLine < H) {
    const y = bestLine;
    for (let x = 0; x < W; x++) lineArr[x] = grid[y * W + x];
    const probs = lineProbs(rowLines[y], lineArr.subarray(0, W));
    for (let x = 0; x < W; x++) {
      if (lineArr[x] !== UNKNOWN) continue;
      const dev = Math.abs(probs[x] - 0.5);
      if (dev > bestDev) {
        bestDev = dev;
        cell = y * W + x;
        cellP = probs[x];
      }
    }
  } else {
    const x = bestLine - H;
    for (let y = 0; y < H; y++) lineArr[y] = grid[y * W + x];
    const probs = lineProbs(colLines[x], lineArr.subarray(0, H));
    for (let y = 0; y < H; y++) {
      if (lineArr[y] !== UNKNOWN) continue;
      const dev = Math.abs(probs[y] - 0.5);
      if (dev > bestDev) {
        bestDev = dev;
        cell = y * W + x;
        cellP = probs[y];
      }
    }
  }

  const cx = cell % W;
  const cy = (cell - cx) / W;
  const order = cellP >= 0.5 ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    budget.left--;
    const next = grid.slice();
    next[cell] = v;
    const r = search(P, next, budget, [cy, H + cx]);
    if (r) return r;
    if (budget.left <= 0) return null;
  }
  return null;
}

// ---------------------------------------------------------------------------
// Cell local search (the second weapon, for the large, loose puzzles where
// exact search explodes). The grid starts from random row placements, so
// every row already satisfies its clue. The energy of a grid is the sum over
// every row and column of the minimum number of cell flips that would make
// the line match its clue — an edit distance to the line's automaton,
// computed exactly by a forward/backward DP kept per line. A step picks a
// violated line, evaluates every cell flip in it exactly (the DP gives the
// cost of forcing any cell to either value in O(states)), and flips the best
// cell, with occasional random flips for noise; stalls trigger a kick that
// re-samples a few rows. All randomness comes from a fixed-seed PRNG and all
// budgets are step counts, so two runs agree byte for byte.
// ---------------------------------------------------------------------------
const LS_STEPS = 12000;
const LS_STALL = 6000;
const INF = 1e9;

function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// Forward/backward placement counts of a line (Float64; the backward table
// is what placement sampling walks along).
function lineCounts(L, line) {
  const n = line.length;
  const S = L.count;
  const f = new Float64Array((n + 1) * S);
  const b = new Float64Array((n + 1) * S);
  f[L.start] = 1;
  for (let i = 0; i < n; i++) {
    const base = i * S;
    const next = base + S;
    const v = line[i];
    for (let s = 0; s < S; s++) {
      const w = f[base + s];
      if (w === 0) continue;
      if (v !== FILLED) {
        const t = L.onEmpty[s];
        if (t >= 0) f[next + t] += w;
      }
      if (v !== EMPTY) {
        const t = L.onFill[s];
        if (t >= 0) f[next + t] += w;
      }
    }
  }
  const last = n * S;
  for (const a of L.accept) b[last + a] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const base = i * S;
    const next = base + S;
    const v = line[i];
    for (let s = 0; s < S; s++) {
      let w = 0;
      if (v !== FILLED) {
        const t = L.onEmpty[s];
        if (t >= 0) w += b[next + t];
      }
      if (v !== EMPTY) {
        const t = L.onFill[s];
        if (t >= 0) w += b[next + t];
      }
      b[base + s] = w;
    }
  }
  return { f, b };
}

// A near-uniform random placement of the line, sampled along the counts.
function samplePlacement(L, n, rand) {
  const empty = new Int8Array(n);
  const { b } = lineCounts(L, empty);
  const S = L.count;
  const out = new Int8Array(n);
  let s = L.start;
  for (let i = 0; i < n; i++) {
    const next = (i + 1) * S;
    const te = L.onEmpty[s];
    const tf = L.onFill[s];
    const we = te >= 0 ? b[next + te] : 0;
    const wf = tf >= 0 ? b[next + tf] : 0;
    let v;
    if (we + wf === 0) v = EMPTY; // cannot happen for a feasible clue
    else v = rand() * (we + wf) < wf ? FILLED : EMPTY;
    out[i] = v;
    s = v === FILLED ? tf : te;
  }
  return out;
}

function localSearch(P, seed) {
  const { W, H, rowLines, colLines } = P;
  const rand = mulberry32(seed);
  const bits = new Int8Array(W * H);
  for (let y = 0; y < H; y++) {
    const p = samplePlacement(rowLines[y], W, rand);
    for (let x = 0; x < W; x++) bits[y * W + x] = p[x];
  }

  function makeDP(L, n) {
    return { L, n, S: L.count, f: new Int32Array((n + 1) * L.count), b: new Int32Array((n + 1) * L.count), cost: 0 };
  }
  const rowDP = [];
  const colDP = [];
  for (let y = 0; y < H; y++) rowDP.push(makeDP(rowLines[y], W));
  for (let x = 0; x < W; x++) colDP.push(makeDP(colLines[x], H));

  function build(dp, get) {
    const { L, n, S, f, b } = dp;
    f.fill(INF);
    b.fill(INF);
    f[L.start] = 0;
    for (let i = 0; i < n; i++) {
      const base = i * S;
      const next = base + S;
      const cur = get(i);
      for (let s = 0; s < S; s++) {
        const w = f[base + s];
        if (w >= INF) continue;
        const te = L.onEmpty[s];
        if (te >= 0) {
          const c = w + (cur === EMPTY ? 0 : 1);
          if (c < f[next + te]) f[next + te] = c;
        }
        const tf = L.onFill[s];
        if (tf >= 0) {
          const c = w + (cur === FILLED ? 0 : 1);
          if (c < f[next + tf]) f[next + tf] = c;
        }
      }
    }
    for (const a of L.accept) b[n * S + a] = 0;
    for (let i = n - 1; i >= 0; i--) {
      const base = i * S;
      const next = base + S;
      const cur = get(i);
      for (let s = 0; s < S; s++) {
        let best = INF;
        const te = L.onEmpty[s];
        if (te >= 0 && b[next + te] < INF) best = Math.min(best, (cur === EMPTY ? 0 : 1) + b[next + te]);
        const tf = L.onFill[s];
        if (tf >= 0 && b[next + tf] < INF) best = Math.min(best, (cur === FILLED ? 0 : 1) + b[next + tf]);
        b[base + s] = best;
      }
    }
    dp.cost = b[L.start];
  }
  // Min flips of the line over target strings whose cell i equals v.
  function gVal(dp, i, v, cur) {
    const { L, S, f, b } = dp;
    let best = INF;
    for (let s = 0; s < S; s++) {
      const w = f[i * S + s];
      if (w >= INF) continue;
      const t = v === FILLED ? L.onFill[s] : L.onEmpty[s];
      if (t < 0) continue;
      const rest = b[(i + 1) * S + t];
      if (rest >= INF) continue;
      const c = w + (cur === v ? 0 : 1) + rest;
      if (c < best) best = c;
    }
    return best;
  }
  const buildRow = (y) => build(rowDP[y], (i) => bits[y * W + i]);
  const buildCol = (x) => build(colDP[x], (i) => bits[i * W + x]);
  for (let y = 0; y < H; y++) buildRow(y);
  for (let x = 0; x < W; x++) buildCol(x);
  let energy = 0;
  for (const d of rowDP) energy += d.cost;
  for (const d of colDP) energy += d.cost;
  let bestEnergy = energy;
  let bestBits = bits.slice();
  let stall = 0;

  for (let step = 0; step < LS_STEPS; step++) {
    if (energy === 0) return bits;
    // A violated line, chosen at random among the violators.
    let totalBad = 0;
    for (let y = 0; y < H; y++) if (rowDP[y].cost > 0) totalBad++;
    for (let x = 0; x < W; x++) if (colDP[x].cost > 0) totalBad++;
    let pick = Math.floor(rand() * totalBad);
    let isRow = true;
    let li = -1;
    for (let y = 0; y < H && li < 0; y++) if (rowDP[y].cost > 0 && pick-- === 0) li = y;
    if (li < 0) {
      isRow = false;
      for (let x = 0; x < W && li < 0; x++) if (colDP[x].cost > 0 && pick-- === 0) li = x;
    }
    const dp = isRow ? rowDP[li] : colDP[li];
    const n = dp.n;
    let bestDelta = Infinity;
    let bestI = -1;
    for (let i = 0; i < n; i++) {
      const cx = isRow ? i : li;
      const cy = isRow ? li : i;
      const cur = bits[cy * W + cx];
      const nv = cur === FILLED ? EMPTY : FILLED;
      const cross = isRow ? colDP[cx] : rowDP[cy];
      const d = (gVal(dp, i, nv, cur) - dp.cost) + (gVal(cross, isRow ? cy : cx, nv, cur) - cross.cost);
      if (d < bestDelta) {
        bestDelta = d;
        bestI = i;
      }
    }
    let fi = bestI;
    if (rand() < 0.08) fi = Math.floor(rand() * n); // noise flip
    const fx = isRow ? fi : li;
    const fy = isRow ? li : fi;
    bits[fy * W + fx] = bits[fy * W + fx] === FILLED ? EMPTY : FILLED;
    energy -= rowDP[fy].cost + colDP[fx].cost;
    buildRow(fy);
    buildCol(fx);
    energy += rowDP[fy].cost + colDP[fx].cost;
    if (energy < bestEnergy) {
      bestEnergy = energy;
      bestBits = bits.slice();
      stall = 0;
    } else {
      stall++;
    }
    if (stall >= LS_STALL) {
      // Kick: re-sample a few rows and rebuild everything.
      for (let k = 0; k < 6; k++) {
        const y = Math.floor(rand() * H);
        const p = samplePlacement(rowLines[y], W, rand);
        for (let x = 0; x < W; x++) bits[y * W + x] = p[x];
      }
      for (let y = 0; y < H; y++) buildRow(y);
      for (let x = 0; x < W; x++) buildCol(x);
      energy = 0;
      for (const d of rowDP) energy += d.cost;
      for (const d of colDP) energy += d.cost;
      if (energy < bestEnergy) {
        bestEnergy = energy;
        bestBits = bits.slice();
      }
      stall = 0;
    }
  }
  return bestEnergy === 0 ? bestBits : null;
}

function solvePuzzle(P, index) {
  const grid = new Int8Array(P.W * P.H);
  // Exact search wins quickly on small boards; on large ones it is only a
  // token attempt before local search takes over.
  const budget = { left: P.W * P.H <= 1600 ? NODE_BUDGET : 1500 };
  const all = [];
  for (let i = 0; i < P.H + P.W; i++) all.push(i);
  let solved = search(P, grid, budget, all);
  if (!solved) solved = localSearch(P, 0x9e3779b9 + index * 0x85ebca6b);
  // Fall back to whatever propagation reached (unknowns written empty): the
  // answer stays well-formed even if the budget ever runs out.
  const out = solved ?? grid;
  const rows = [];
  for (let y = 0; y < P.H; y++) {
    let row = '';
    for (let x = 0; x < P.W; x++) row += out[y * P.W + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  return rows.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const rows = lines.slice(1, 1 + H).map(clue);
  const cols = lines.slice(1 + H, 1 + H + W).map(clue);
  return {
    W,
    H,
    rowLines: rows.map(buildLine),
    colLines: cols.map(buildLine),
  };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
for (let k = 0; k < ids.length; k++) {
  const id = ids[k];
  const P = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solvePuzzle(P, k));
}
