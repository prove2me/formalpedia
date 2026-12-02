-- Prove2me | Definitions.hex_23.hex_0a.Def_CountingLinExt33_DeadlineDPRAM
-- name    : CountingLinExt33_DeadlineDPRAM
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T13:58:32.386698+00:00
-- url     : https://prove2.me/theorems/230a9ca9-2790-510a-8b53-46205d9e0410
-- title:
--   RAM memory layout and program definitions for weighted deadline DP
-- statement:
--   Defines the RAM register allocation, array bases (`baseR`, `baseB`, `heapBase`), value bound `valBound`, trie and DFS state invariants (`StaticInv`, `TrieInv`), and structured RAM programs for the weighted deadline dynamic program.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Section 3.3

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_e6.hex_66.Def_CountingLinExt33_RAMLib
import Definitions.hex_37.hex_31.Def_CountingLinExt33_DeadlineDPAlgo

set_option autoImplicit false

/-!
# General Deadline DP on Logarithmic-Cost RAM (`DeadlineDPRAM`)

Given a poset strict order matrix `R` (at `baseR n`) and an antichain indicator `B`
(at `baseB n`), computes `extensionCount P` into register `rAns` (= 7) in
`O(poly(n) * (1 + totalStates P B))` RAM steps using:
- Iterative DFS over `active P B` with Floyd-Warshall acyclicity tests,
- Layer-by-layer DP with linked-list state tables and an `(n + 1)`-ary trie
  allocated from a single bump-allocator heap.
-/

namespace DeadlineDPRAM

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP

/-! ## Register & Memory Layout -/

abbrev rN         : ℕ := 0
abbrev rZ         : ℕ := 1
abbrev r1         : ℕ := 2
abbrev rNN        : ℕ := 3
abbrev rNp1       : ℕ := 4
abbrev rKeyLen    : ℕ := 5   -- 2 * n + 1
abbrev rRecW      : ℕ := 6   -- 2 * n + 3
abbrev rAns       : ℕ := 7
abbrev rBaseR     : ℕ := 8
abbrev rBaseB     : ℕ := 9
abbrev rBaseAct   : ℕ := 10
abbrev rActLen    : ℕ := 11
abbrev rBaseG     : ℕ := 12
abbrev rBaseCh    : ℕ := 13
abbrev rBaseQ     : ℕ := 14
abbrev rBaseKey   : ℕ := 15
abbrev rHeapBase  : ℕ := 16
abbrev rHeap      : ℕ := 17
abbrev rDfsDepth  : ℕ := 18
abbrev rDfsActive : ℕ := 19

-- DP layer state (20..29)
abbrev rLayer     : ℕ := 20
abbrev rLayerRem  : ℕ := 21
abbrev rCurHead   : ℕ := 22
abbrev rNxtHead   : ℕ := 23
abbrev rTrieRoot  : ℕ := 24
abbrev rNode      : ℕ := 25
abbrev rWeight    : ℕ := 26
abbrev rStateKey  : ℕ := 27
abbrev rAddW      : ℕ := 28
abbrev rTriePtr   : ℕ := 29

-- Inner loop counters (30..35)
abbrev rI         : ℕ := 30
abbrev rIRem      : ℕ := 31
abbrev rJ         : ℕ := 32
abbrev rJRem      : ℕ := 33
abbrev rK         : ℕ := 34
abbrev rKRem      : ℕ := 35

-- Scratch temporaries (36..49)
abbrev rT0        : ℕ := 36
abbrev rT1        : ℕ := 37
abbrev rT2        : ℕ := 38
abbrev rT3        : ℕ := 39
abbrev rT4        : ℕ := 40
abbrev rT5        : ℕ := 41
abbrev rT6        : ℕ := 42
abbrev rT7        : ℕ := 43
abbrev rT8        : ℕ := 44
abbrev rT9        : ℕ := 45
abbrev rT10       : ℕ := 46
abbrev rT11       : ℕ := 47
abbrev rT12       : ℕ := 48
abbrev rT13       : ℕ := 49

-- Additional loop counters for deep loops (50..55)
abbrev rL0        : ℕ := 50
abbrev rL0Rem     : ℕ := 51
abbrev rL1        : ℕ := 52
abbrev rL1Rem     : ℕ := 53
abbrev r2N        : ℕ := 54  -- 2 * n

def baseR    (n : ℕ) : ℕ := 64
def baseB    (n : ℕ) : ℕ := 64 + n * n
def baseAct  (n : ℕ) : ℕ := 64 + n * n + n
def baseG    (n : ℕ) : ℕ := 64 + n * n + 2 * n
def baseCh   (n : ℕ) : ℕ := 64 + n * n + 3 * n
def baseQ    (n : ℕ) : ℕ := 64 + n * n + 4 * n + 1
def baseKey  (n : ℕ) : ℕ := 64 + 2 * n * n + 4 * n + 1
def heapBase (n : ℕ) : ℕ := 64 + 2 * n * n + 6 * n + 2

/-- Global value/address bound for `Exec`: polynomial bit-length `O(n^2)`. -/
def valBound (n : ℕ) : ℕ := 10000 * (n + 2) ^ (3 * n + 8)

lemma heapBase_ge (n : ℕ) : 64 ≤ heapBase n := by unfold heapBase; omega

lemma valBound_ge_heapBase (n : ℕ) : heapBase n + 1000 ≤ valBound n := by
  unfold heapBase valBound
  have h1 : (n + 2) ^ 2 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  nlinarith

/-! ## Small Reusable Combinators -/

/-- Zero `lenReg` words starting at `baseReg` using loop counters `idx, rem` and scratch `tmp`. -/
def stmtZeroBlock (baseReg lenReg idx rem tmp : ℕ) : Stmt :=
  .forRange rZ r1 idx rem lenReg (.arrayStore baseReg idx rZ tmp)

/-- Copy `lenReg` words from `srcReg` to `dstReg` using loop counters `idx, rem` and scratch `tVal, tAddr`. -/
def stmtCopyBlock (srcReg dstReg lenReg idx rem tVal tAddr : ℕ) : Stmt :=
  .forRange rZ r1 idx rem lenReg
    (.seqs [
      .arrayLoad tVal srcReg idx tAddr,
      .arrayStore dstReg idx tVal tAddr
    ])

/-- Compute `dst := a * b` by repeated addition (`forRange b: dst += a`). -/
def stmtMul (dst a b idx rem : ℕ) : Stmt :=
  .seqs [
    .const dst 0,
    .forRange rZ r1 idx rem b (.add dst dst a)
  ]

/-- Set `dst := 1` iff `rA == rB` (else `0`), using scratch `t1, t2`. -/
def stmtEq (dst rA rB t1 t2 : ℕ) : Stmt :=
  .seqs [
    .const dst 0,
    .sub t1 rA rB,
    .ifZero rZ t1
      (.seqs [
        .sub t2 rB rA,
        .ifZero rZ t2 (.const dst 1) .nop
      ])
      .nop
  ]

/-! ## Subroutine 1: In-place Floyd-Warshall on an `n × n` 0/1 Matrix -/

/-- In-place Floyd-Warshall Boolean transitive closure on the `n × n` matrix at `baseMatReg`.
    Uses registers `rI, rIRem, rJ, rJRem, rK, rKRem, rT0..rT6`. -/
def progFloydWarshall (baseMatReg : ℕ) : Stmt :=
  .seqs [
    .mov rZ rT0 baseMatReg, -- rT0 = base + k * n
    .forRange rZ r1 rI rIRem rN -- k = rI
      (.seqs [
        .mov rZ rT1 baseMatReg, -- rT1 = base + i * n
        .forRange rZ r1 rJ rJRem rN -- i = rJ
          (.seqs [
            .arrayLoad rT2 rT1 rI rT3, -- rT2 = M[i, k]
            .ifNz rZ rT2
              (.forRange rZ r1 rK rKRem rN -- j = rK
                (.seqs [
                  .arrayLoad rT4 rT0 rK rT5, -- rT4 = M[k, j]
                  .ifNz rZ rT4 (.arrayStore rT1 rK r1 rT6) .nop
                ]))
              .nop,
            .add rT1 rT1 rN
          ]),
        .add rT0 rT0 rN
      ])
  ]

/-! ## Subroutine 2: Build Augmented Adjacency `Q`, Close It, and Check Acyclicity -/

/-- Build `Q = boolClosure (augAdj R B g)` at `rBaseQ` and set `rT0 := 1` iff acyclic (`∀ x, Q[x,x] = 0`).
    Uses `rI..rKRem, rL0..rL1Rem, rT0..rT13`. -/
def progBuildAugAndClose : Stmt :=
  .seqs [
    -- 1. Copy R (n * n words) to Q
    stmtCopyBlock rBaseR rBaseQ rNN rI rIRem rT0 rT1,
    -- 2. For v = 0 .. n-1: if g[v] < n, add edges (g[v], y) for y ∈ successors(v) \ {g[v]}
    .mov rZ rT7 rBaseR, -- rT7 = rBaseR + v * n
    .forRange rZ r1 rL0 rL0Rem rN -- v = rL0
      (.seqs [
        .arrayLoad rT8 rBaseG rL0 rT9, -- rT8 = g[v]
        .sub rT9 rN rT8,               -- rT9 = n - g[v] (> 0 iff g[v] < n)
        .ifNz rZ rT9
          (.seqs [
            -- Compute rT10 = rBaseQ + g[v] * n
            stmtMul rT10 rT8 rN rI rIRem,
            .add rT10 rT10 rBaseQ,
            -- Loop y = 0 .. n-1
            .forRange rZ r1 rJ rJRem rN
              (.seqs [
                .arrayLoad rT11 rBaseB rJ rT12, -- B[y]
                .ifZero rZ rT11
                  (.seqs [
                    .arrayLoad rT11 rT7 rJ rT12, -- R[v, y]
                    .ifNz rZ rT11
                      (.seqs [
                        stmtEq rT11 rT8 rJ rT12 rT13, -- g[v] == y?
                        .ifZero rZ rT11 (.arrayStore rT10 rJ r1 rT12) .nop
                      ])
                      .nop
                  ])
                  .nop
              ])
          ])
          .nop,
        .add rT7 rT7 rN
      ]),
    -- 3. Transitive closure on Q
    progFloydWarshall rBaseQ,
    -- 4. Check diagonal: rT0 := 1 iff ∀ x, Q[x, x] = 0
    .const rT0 1,
    .mov rZ rT1 rBaseQ, -- rT1 = rBaseQ + x * n
    .forRange rZ r1 rI rIRem rN
      (.seqs [
        .arrayLoad rT2 rT1 rI rT3,
        .ifNz rZ rT2 (.const rT0 0) .nop,
        .add rT1 rT1 rN
      ])
  ]

/-! ## Subroutine 3: `(n + 1)`-ary Trie Upsert -/

/-- Upsert key `tmpKey[0 .. 2*n]` (at `rBaseKey`) with weight `rAddW` into the trie at `rTrieRoot`
    and linked list `rNxtHead`, allocating new nodes/records from `rHeap`.
    Uses `rJ, rJRem, rK, rKRem, rTriePtr, rT0..rT5`. Preserves `rI, rIRem, rL0..rL1Rem, rNode, rWeight, rStateKey`. -/
def progTrieUpsert : Stmt :=
  .seqs [
    .mov rZ rTriePtr rTrieRoot,
    -- Walk internal levels d = 0 .. 2*n - 1
    .forRange rZ r1 rJ rJRem r2N
      (.seqs [
        .arrayLoad rT0 rBaseKey rJ rT1, -- kd = tmpKey[d]
        .arrayLoad rT2 rTriePtr rT0 rT3, -- child = mem[ptr + kd]
        .ifZero rZ rT2
          (.seqs [
            .mov rZ rT2 rHeap,
            stmtZeroBlock rHeap rNp1 rK rKRem rT4,
            .add rHeap rHeap rNp1,
            .arrayStore rTriePtr rT0 rT2 rT4
          ])
          .nop,
        .mov rZ rTriePtr rT2
      ]),
    -- Leaf level d = 2*n
    .arrayLoad rT0 rBaseKey r2N rT1,     -- klast = tmpKey[2*n]
    .arrayLoad rT2 rTriePtr rT0 rT3,     -- rec = mem[ptr + klast]
    .ifZero rZ rT2
      (.seqs [
        .mov rZ rT2 rHeap,
        .store rT2 rNxtHead,             -- mem[rec] := nxtHead
        .add rT3 rT2 r1,
        .store rT3 rAddW,                -- mem[rec + 1] := rAddW
        .add rT3 rT3 r1,                 -- rT3 = rec + 2
        stmtCopyBlock rBaseKey rT3 rKeyLen rK rKRem rT4 rT5,
        .add rHeap rHeap rRecW,
        .mov rZ rNxtHead rT2,
        .arrayStore rTriePtr rT0 rT2 rT4
      ])
      (.seqs [
        .add rT3 rT2 r1,                 -- rT3 = rec + 1
        .load rT4 rT3,
        .add rT4 rT4 rAddW,
        .store rT3 rT4
      ])
  ]

/-! ## Subroutine 4: Inner DP for a Fixed Compatible Pattern `g` (with `Q` at `rBaseQ`) -/

/-- Process all antichain transitions from `(rStateKey, rWeight)`.
    Uses `rI, rIRem` for `c = 0 .. n` and `rJ..rT7` inside. -/
def progAntichainSteps : Stmt :=
  .forRange rZ r1 rI rIRem rNp1 -- c = 0 .. n
    (.seqs [
      .add rT6 rStateKey rN,
      .arrayLoad rT7 rT6 rI rT8, -- qc = s.q[c]
      .ifNz rZ rT7
        (.seqs [
          stmtCopyBlock rStateKey rBaseKey rKeyLen rJ rJRem rT8 rT9,
          .add rT8 rBaseKey rN,
          .dec r1 rT7,           -- qc - 1
          .arrayStore rT8 rI rT7 rT9,
          .inc r1 rT7,           -- restore qc
          stmtMul rAddW rWeight rT7 rJ rJRem,
          progTrieUpsert
        ])
        .nop
    ])

/-- Process all core transitions from `(rStateKey, rWeight)`.
    Uses `rI, rIRem` for `x = 0 .. n - 1`, `rL0, rL0Rem` for `v`, `rL1, rL1Rem` for `z`. -/
def progCoreSteps : Stmt :=
  .forRange rZ r1 rI rIRem rN -- x = rI
    (.seqs [
      -- Check B[x] == 0 and s.I[x] == 0
      .arrayLoad rT6 rBaseB rI rT7,
      .ifZero rZ rT6
        (.seqs [
          .arrayLoad rT6 rStateKey rI rT7,
          .ifZero rZ rT6
            (.seqs [
              -- Check IdealOn: rT6 := 1 iff ∀ y, B[y] = 0 → Q[y, x] = 1 → s.I[y] = 1
              .const rT6 1,
              .mov rZ rT7 rBaseQ, -- rT7 = rBaseQ + y * n
              .forRange rZ r1 rL0 rL0Rem rN -- y = rL0
                (.seqs [
                  .arrayLoad rT8 rBaseB rL0 rT9,
                  .ifZero rZ rT8
                    (.seqs [
                      .arrayLoad rT8 rT7 rI rT9, -- Q[y, x]
                      .ifNz rZ rT8
                        (.seqs [
                          .arrayLoad rT8 rStateKey rL0 rT9, -- s.I[y]
                          .ifZero rZ rT8 (.const rT6 0) .nop
                        ])
                        .nop
                    ])
                    .nop,
                  .add rT7 rT7 rN
                ]),
              -- Check upperCore deadline: if (∃ v ∈ B, R[v, x] = 1) then s.q[x] must be 0
              .ifNz rZ rT6
                (.seqs [
                  .add rT8 rStateKey rN,
                  .arrayLoad rT8 rT8 rI rT9, -- s.q[some x]
                  .ifNz rZ rT8
                    (.seqs [
                      .mov rZ rT7 rBaseR, -- rT7 = rBaseR + v * n
                      .forRange rZ r1 rL0 rL0Rem rN -- v = rL0
                        (.seqs [
                          .arrayLoad rT8 rBaseB rL0 rT9,
                          .ifNz rZ rT8
                            (.seqs [
                              .arrayLoad rT8 rT7 rI rT9, -- R[v, x]
                              .ifNz rZ rT8 (.const rT6 0) .nop
                            ])
                            .nop,
                          .add rT7 rT7 rN
                        ])
                    ])
                    .nop
                ])
                .nop,
              -- If valid, construct target key and upsert
              .ifNz rZ rT6
                (.seqs [
                  stmtCopyBlock rStateKey rBaseKey rKeyLen rJ rJRem rT8 rT9,
                  .arrayStore rBaseKey rI r1 rT9, -- insert x into I
                  -- Compute newly released elements v ∈ B
                  -- rT7 = rBaseR + x * n (row x of R)
                  stmtMul rT7 rI rN rJ rJRem,
                  .add rT7 rT7 rBaseR,
                  .forRange rZ r1 rL0 rL0Rem rN -- v = rL0
                    (.seqs [
                      .arrayLoad rT8 rBaseB rL0 rT9, -- B[v]
                      .ifNz rZ rT8
                        (.seqs [
                          .arrayLoad rT8 rT7 rL0 rT9, -- R[x, v]
                          .ifNz rZ rT8
                            (.seqs [
                              -- Check ∀ z, B[z] = 0 → R[z, v] = 1 → z = x ∨ s.I[z] = 1
                              .const rT10 1,
                              .mov rZ rT11 rBaseR, -- rT11 = rBaseR + z * n
                              .forRange rZ r1 rL1 rL1Rem rN -- z = rL1
                                (.seqs [
                                  .arrayLoad rT12 rBaseB rL1 rT13,
                                  .ifZero rZ rT12
                                    (.seqs [
                                      .arrayLoad rT12 rT11 rL0 rT13, -- R[z, v]
                                      .ifNz rZ rT12
                                        (.seqs [
                                          .arrayLoad rT12 rStateKey rL1 rT13, -- s.I[z]
                                          .ifZero rZ rT12
                                            (.seqs [
                                              stmtEq rT12 rL1 rI rT8 rT13, -- z == x?
                                              .ifZero rZ rT12 (.const rT10 0) .nop
                                            ])
                                            .nop
                                        ])
                                        .nop
                                    ])
                                    .nop,
                                  .add rT11 rT11 rN
                                ]),
                              .ifNz rZ rT10
                                (.seqs [
                                  .arrayLoad rT11 rBaseG rL0 rT12, -- c = g[v]
                                  .add rT12 rBaseKey rN,
                                  .add rT12 rT12 rT11,             -- addr of tmpKey[n + c]
                                  .load rT13 rT12,
                                  .inc r1 rT13,
                                  .store rT12 rT13
                                ])
                                .nop
                            ])
                            .nop
                        ])
                        .nop
                    ]),
                  .mov rZ rAddW rWeight,
                  progTrieUpsert
                ])
                .nop
            ])
            .nop
        ])
        .nop
    ])

/-- Run the full `n`-layer Deadline DP for the current pattern `g` (with `Q` at `rBaseQ`)
    and add `dpPaths P B g hg n (dpTerminal B)` to `rAns`. -/
def progDPRun : Stmt :=
  .seqs [
    -- 1. Reset heap
    .mov rZ rHeap rHeapBase,
    -- 2. Build dpInitial in tmpKey[0..2*n]
    stmtZeroBlock rBaseKey rKeyLen rI rIRem rT0,
    .forRange rZ r1 rI rIRem rN -- v = rI
      (.seqs [
        .arrayLoad rT0 rBaseB rI rT1,
        .ifNz rZ rT0
          (.seqs [
            -- Check predecessors P B v = ∅ (i.e. ∀ z, B[z] = 0 → R[z, v] = 0)
            .const rT0 1,
            .mov rZ rT1 rBaseR, -- rBaseR + z * n
            .forRange rZ r1 rJ rJRem rN -- z = rJ
              (.seqs [
                .arrayLoad rT2 rBaseB rJ rT3,
                .ifZero rZ rT2
                  (.seqs [
                    .arrayLoad rT2 rT1 rI rT3, -- R[z, v]
                    .ifNz rZ rT2 (.const rT0 0) .nop
                  ])
                  .nop,
                .add rT1 rT1 rN
              ]),
            .ifNz rZ rT0
              (.seqs [
                .arrayLoad rT1 rBaseG rI rT2, -- c = g[v]
                .add rT2 rBaseKey rN,
                .add rT2 rT2 rT1,
                .load rT3 rT2,
                .inc r1 rT3,
                .store rT2 rT3
              ])
              .nop
          ])
          .nop
      ]),
    -- 3. Allocate initial linked-list node at rCurHead
    .mov rZ rCurHead rHeap,
    .store rCurHead rZ,                -- next = 0
    .add rT0 rCurHead r1,
    .store rT0 r1,                     -- weight = 1
    .add rT0 rT0 r1,                   -- rT0 = curHead + 2
    stmtCopyBlock rBaseKey rT0 rKeyLen rI rIRem rT1 rT2,
    .add rHeap rHeap rRecW,
    -- 4. Run n layers
    .forRange rZ r1 rLayer rLayerRem rN
      (.seqs [
        .const rNxtHead 0,
        .mov rZ rTrieRoot rHeap,
        stmtZeroBlock rHeap rNp1 rI rIRem rT0,
        .add rHeap rHeap rNp1,
        .mov rZ rNode rCurHead,
        .whileNz rZ rNode
          (.seqs [
            .add rT0 rNode r1,
            .load rWeight rT0,
            .add rStateKey rT0 r1,
            progAntichainSteps,
            progCoreSteps,
            .load rNode rNode
          ]),
        .mov rZ rCurHead rNxtHead
      ]),
    -- 5. Scan final layer for dpTerminal B: I = core B (key[x] == 1 - B[x]) and q == 0
    .mov rZ rNode rCurHead,
    .whileNz rZ rNode
      (.seqs [
        .add rT0 rNode r1,
        .load rWeight rT0,
        .add rStateKey rT0 r1,
        .const rT1 1, -- isTerminal flag
        .forRange rZ r1 rI rIRem rN
          (.seqs [
            .arrayLoad rT2 rBaseB rI rT3,
            .sub rT2 r1 rT2, -- expected = 1 - B[x]
            .arrayLoad rT3 rStateKey rI rT4,
            stmtEq rT4 rT2 rT3 rT5 rT6,
            .ifZero rZ rT4 (.const rT1 0) .nop
          ]),
        .add rT2 rStateKey rN,
        .forRange rZ r1 rI rIRem rNp1
          (.seqs [
            .arrayLoad rT3 rT2 rI rT4,
            .ifNz rZ rT3 (.const rT1 0) .nop
          ]),
        .ifNz rZ rT1 (.add rAns rAns rWeight) .nop,
        .load rNode rNode
      ])
  ]

/-! ## Subroutine 5: Iterative DFS over `active P B` -/

/-- Backtrack one level in the DFS stack (or terminate if `rDfsDepth == 0`). -/
def stmtBacktrack : Stmt :=
  .ifZero rZ rDfsDepth
    (.const rDfsActive 0)
    (.seqs [
      .dec r1 rDfsDepth,
      .arrayLoad rT0 rBaseAct rDfsDepth rT1, -- v = act[depth]
      .arrayStore rBaseG rT0 rN rT1,         -- g[v] := none (= n)
      .arrayLoad rT0 rBaseCh rDfsDepth rT1,  -- c = choice[depth]
      .inc r1 rT0,
      .arrayStore rBaseCh rDfsDepth rT0 rT1  -- choice[depth] := c + 1
    ])

/-- Build `activeList R B` at `rBaseAct` (length in `rActLen`), initialize `g := none`,
    and run the iterative DFS accumulating `extensionCount P` in `rAns`. -/
def progDFSRun : Stmt :=
  .seqs [
    -- 1. Build activeList
    .const rActLen 0,
    .mov rZ rT0 rBaseR, -- rBaseR + v * n
    .forRange rZ r1 rI rIRem rN -- v = rI
      (.seqs [
        .arrayLoad rT1 rBaseB rI rT2,
        .ifNz rZ rT1
          (.seqs [
            .const rT1 0, -- hasSuccessor flag
            .forRange rZ r1 rJ rJRem rN -- y = rJ
              (.seqs [
                .arrayLoad rT2 rBaseB rJ rT3,
                .ifZero rZ rT2
                  (.seqs [
                    .arrayLoad rT2 rT0 rJ rT3, -- R[v, y]
                    .ifNz rZ rT2 (.const rT1 1) .nop
                  ])
                  .nop
              ]),
            .ifNz rZ rT1
              (.seqs [
                .arrayStore rBaseAct rActLen rI rT2,
                .inc r1 rActLen
              ])
              .nop
          ])
          .nop,
        .add rT0 rT0 rN
      ]),
    -- 2. Initialize g[0..n-1] := n (none), choice[0] := 0, depth := 0, active := 1, ans := 0
    .forRange rZ r1 rI rIRem rN (.arrayStore rBaseG rI rN rT0),
    .store rBaseCh rZ,
    .const rDfsDepth 0,
    .const rDfsActive 1,
    .const rAns 0,
    -- 3. Iterative DFS loop
    .whileNz rZ rDfsActive
      (.seqs [
        .sub rT0 rActLen rDfsDepth,
        .ifZero rZ rT0
          -- Leaf: depth == actLen
          (.seqs [
            progBuildAugAndClose,
            progDPRun,
            stmtBacktrack
          ])
          -- Internal node: depth < actLen
          (.seqs [
            .arrayLoad rT1 rBaseCh rDfsDepth rT2, -- y = choice[depth]
            .sub rT2 rN rT1,                      -- n - y
            .ifZero rZ rT2
              -- y == n: backtrack
              stmtBacktrack
              -- y < n: try assigning g[act[depth]] := y
              (.seqs [
                .arrayLoad rT3 rBaseAct rDfsDepth rT4, -- v = act[depth]
                .arrayLoad rT4 rBaseB rT1 rT5,         -- B[y]
                .ifZero rZ rT4
                  (.seqs [
                    stmtMul rT4 rT3 rN rI rIRem,
                    .add rT4 rT4 rBaseR,
                    .arrayLoad rT5 rT4 rT1 rT6,        -- R[v, y]
                    .ifNz rZ rT5
                      (.seqs [
                        .arrayStore rBaseG rT3 rT1 rT6, -- g[v] := y
                        progBuildAugAndClose,           -- sets rT0 = 1 iff acyclic
                        .ifNz rZ rT0
                          (.seqs [
                            .inc r1 rDfsDepth,
                            .arrayStore rBaseCh rDfsDepth rZ rT6
                          ])
                          (.seqs [
                            -- Not acyclic: undo g[v] := n and advance choice[depth]
                            .arrayLoad rT3 rBaseAct rDfsDepth rT6,
                            .arrayStore rBaseG rT3 rN rT6,
                            .arrayLoad rT1 rBaseCh rDfsDepth rT6,
                            .inc r1 rT1,
                            .arrayStore rBaseCh rDfsDepth rT1 rT6
                          ])
                      ])
                      (.seqs [
                        .inc r1 rT1,
                        .arrayStore rBaseCh rDfsDepth rT1 rT6
                      ])
                  ])
                  (.seqs [
                    .inc r1 rT1,
                    .arrayStore rBaseCh rDfsDepth rT1 rT5
                  ])
              ])
          ])
      ])
  ]

/-! ## Setup Scalars (given `rN = n`, `R` at `baseR n`, `B` at `baseB n`) -/

/-- Initialize all scalar registers `rZ..rHeapBase, r2N` from `rN = n`. -/
def progSetupDP : Stmt :=
  .seqs [
    .const rZ 0,
    .const r1 1,
    stmtMul rNN rN rN rI rIRem,
    .add rNp1 rN r1,
    .add r2N rN rN,
    .add rKeyLen r2N r1,
    .add rRecW rKeyLen r1,
    .inc r1 rRecW,
    .const rAns 0,
    .const rBaseR 64,
    .add rBaseB rBaseR rNN,
    .add rBaseAct rBaseB rN,
    .add rBaseG rBaseAct rN,
    .add rBaseCh rBaseG rN,
    .add rBaseQ rBaseCh rNp1,
    .add rBaseKey rBaseQ rNN,
    .add rHeapBase rBaseKey rKeyLen
  ]

/-- Full Deadline DP subroutine (assumes `m 0 = n`, `R` at `baseR n`, `B` at `baseB n`). -/
def progDeadlineDP : Stmt :=
  .seqs [progSetupDP, progDFSRun]

end DeadlineDPRAM


