-- Prove2me | Definitions.hex_5a.hex_84.Def_NodeStableProj_Main_ReleaseProgWrap
-- name    : NodeStableProj_Main_ReleaseProgWrap
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:44:49.007329+00:00
-- url     : https://prove2.me/theorems/5a849700-79c2-5970-8b71-ae0d732f5569
-- title:
--   Real-RAM code of the release program of Theorem 3.5 and the memory invariants between its stages
-- statement:
--   The release program `relProg` is `preP ++ (progG relocated) ++ epiB LP`.
--
--   **Preamble `preP`** (238 instructions): read `D, n, m, ε, δ`; compute `B = ⌈log(4/(δ/2))/(ε/2)⌉`; draw an index `k` in `{0,…,2B}` by inversion of the weights `exp(−(ε/2)·|k−B|)`; set `N = max(1, n+k)`; copy the input aside; run a Fisher–Yates shuffle that assigns to the `j`-th vertex a position in `{0,…,N−1}`; build the table of labels and the relabelled edge list; compute the degree bound `dHat D ε δ N` and the privacy parameter `epsT D ε δ N`; clear all registers.
--
--   **Body:** the projection program `progG`, with jump targets shifted by 238 and each `halt` replaced by a jump to `LP = 238 + |progG|` (`relo`).
--
--   **Epilogue `epiB`:** translate the output labels back through the table and store the degree bound in front of the edge list. `rewB`, `clrB`, `trB` are the loops that rewrite cells through the label array, clear it, and translate the output.
--
--   **Random choices.** `wt`, `cum` are the weights and their partial sums; `sampK εs B U` is the least `k` with `U · (total weight) ≤ (weight of 0..k)`, or `2B`. `fyIdx m u = min(⌊u·m⌋, m−1)` (as a natural number); `fyArr c i` is the array after `i` swaps, swap `j` exchanging positions `j` and `j + c j`. `chc t N j = fyIdx (N−j) (t (1+j))` is the `j`-th choice read from the tape, `qv t N j` the position assigned to the `j`-th vertex, and `psiT t vs N v = qv t N (index of v in vs) + 1` the new label of vertex `v`. `natflat es` is the list of endpoints of `es` in order.
--
--   **State predicates.** `inL D vs es = [D] ++ graphCells vs es` is the integer input, `M2 ε δ` the real input memory. `Parts P` says that the blocks of the preamble sit at their addresses in `P`. `Rg ε δ R`: registers 1, 2, 3 hold `ε, δ, ε/2` and all registers outside `{1,…,13}` are 0. `PgA D n m N Pt`: pointers 11, 12, 13, 18, 31, 32 hold `D, n, m, N, 1, 2`, and pointers outside the list `ptrU` are 0. `FyInv t vs N S A I0 i I` describes the integer memory `I` after `i` steps of the shuffle started from `I0`: cells `A+x` (`x<N`) hold the array after `i` swaps; for `j < i`, cell `−v_j−1` holds `qv j + 1` and cell `4 + qv j` holds `v_j`; cells `4+x` not yet assigned are 0; all other cells (outside `[4,4+N)`, `[A,A+N)` and the cells `−v−1`) agree with `I0`. `PreOut t D Dh N vs es I`: for some table `tbl` of length `N`, `I` agrees with the input layout of the projection program (`Agree`) for parameters `D, Dh`, vertex count `N`, table `tbl` and the relabelled edges, and `tbl` at position `qv t N j` is `vs_j`.
-- source:
--   Theorem 3.5, Lemma B.1 and Appendices B and C of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 12, 30-35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf

import Mathlib
import Definitions.hex_72.hex_4d.Def_NodeStableProj_Main_Release
import Definitions.hex_20.hex_54.Def_NodeStableProj_Main_ReleaseProgCore

/-! The release program of Theorem 3.5 on the real RAM (`relProg`): size estimate by inversion
sampling, Fisher-Yates injection of the vertices into `[N]`, padded relabelled graph, degree bound and
privacy parameter, the relocated projection program, translation of the output; together with the
state predicates describing the memory between its stages. -/

set_option linter.unusedVariables false

section
namespace NodeStableProj.ReleaseProgE
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG

def relo (K L : ℕ) : Instr → Instr
  | .core (.jle i tg) => .core (.jle i (tg + K))
  | .core (.pjle q i tg) => .core (.pjle q i (tg + K))
  | .halt => .core (.pjle 0 0 L)
  | op => op

def rewB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 74 76 (pc + 8)), .iload 79 76, .psub 80 0 79, .psub 80 80 31, .iload 78 80,
    .istore 76 78, .padd 76 76 31, c_ (.pjle 31 31 pc) ]

def clrB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 73 76 (pc + 7)), .iload 79 76, .psub 80 0 79, .psub 80 80 31, .istore 80 0,
    .padd 76 76 31, c_ (.pjle 31 31 pc) ]

def trB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 75 74 (pc + 7)), .iload 76 74, .padd 76 76 72, .iload 77 76, .istore 74 77,
    .padd 74 74 70, c_ (.pjle 70 70 pc) ]

def natflat (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun p => [p.1, p.2]

end NodeStableProj.ReleaseProgE
end

section
namespace NodeStableProj.ReleaseProg5

noncomputable def wt (εs : ℝ) (B j : ℕ) : ℝ := Real.exp (-(εs * |(j : ℝ) - B|))

noncomputable def cum (εs : ℝ) (B k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), wt εs B j

def sampP (εs : ℝ) (B : ℕ) (U : ℝ) (k : ℕ) : Prop :=
  U * cum εs B (2 * B) ≤ cum εs B k ∨ k = 2 * B

open Classical in
noncomputable def sampK (εs : ℝ) (B : ℕ) (U : ℝ) : ℕ :=
  Nat.find (p := sampP εs B U) ⟨2 * B, Or.inr rfl⟩

/-- The index drawn in a block of size `m` from the uniform value `u`. -/
noncomputable def fyIdx (m : ℕ) (u : ℝ) : ℕ := (min ⌊u * (m : ℝ)⌋ ((m : ℤ) - 1)).toNat

/-- The array after `i` swaps, the `j`-th swap exchanging positions `j` and `j + c j`. -/
def fyArr (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | i + 1, x => fyArr c i (Equiv.swap i (i + c i) x)

end NodeStableProj.ReleaseProg5
end

section
namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

def initB : List Instr :=
  [ c_ (.pset 31 1), c_ (.pset 32 2), .iload 11 0, .iload 12 31, .iload 13 32,
    c_ (.load 1 0), c_ (.load 2 31) ]

noncomputable def sizeBB : List Instr :=
  [ c_ (.const 9 2), c_ (.div 3 1 9), c_ (.const 10 4), c_ (.div 11 2 9), c_ (.div 12 10 11),
    .log 12 12, c_ (.const 13 1), c_ (.div 13 13 3), c_ (.mul 12 13 12), c_ (.sub 12 0 12),
    .floor 14 12, .psub 14 0 14, .padd 15 14 14 ]

def weightB (pc : ℕ) : List Instr :=
  [ .psub 17 16 14, c_ (.pjle 17 0 (pc + 3)), c_ (.pjle 0 0 (pc + 4)), .psub 17 0 17,
    .toReal 7 17, c_ (.mul 7 3 7), c_ (.sub 7 0 7), .exp 8 7 ]

def sumB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 16 15 (pc + 2)), c_ (.pjle 0 0 (pc + 13)) ] ++ (weightB (pc + 2) ++
    [ c_ (.add 4 4 8), c_ (.pinc 16), c_ (.pjle 0 0 pc) ])

def drawLoopB (pc : ℕ) : List Instr :=
  weightB pc ++ [ c_ (.add 5 5 8), c_ (.sub 9 6 5), c_ (.jle 9 (pc + 14)),
    c_ (.pjle 15 16 (pc + 14)), c_ (.pinc 16), c_ (.pjle 0 0 pc) ]

noncomputable def nB (pc : ℕ) : List Instr :=
  [ .padd 18 12 16, c_ (.pjle 18 0 (pc + 3)), c_ (.pjle 0 0 (pc + 4)), c_ (.pset 18 1) ]

def scratchB : List Instr :=
  [ c_ (.pset 22 5), .padd 19 18 13, .padd 19 19 13, .padd 19 19 22, c_ (.pset 40 3),
    .padd 41 40 12, .padd 41 41 13, .padd 41 41 13, c_ (.pcopy 45 19) ]

def mvB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 41 40 (pc + 6)), .iload 60 40, .istore 45 60, .padd 40 40 31, .padd 45 45 31,
    c_ (.pjle 31 31 pc) ]

def idxB : List Instr :=
  [ .padd 20 19 12, .padd 21 20 13, .padd 21 21 13, c_ (.pset 23 0) ]

def arrB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 18 23 (pc + 8)), .padd 24 21 23, .istore 24 23, c_ (.pset 25 4), .padd 25 25 23,
    .istore 25 0, c_ (.pinc 23), c_ (.pjle 0 0 pc) ]

def fyB (pc : ℕ) : List Instr :=
  [ c_ (.pjle 12 23 (pc + 26)), .psub 25 18 23, .draw 7, .toReal 9 25, c_ (.mul 9 7 9),
    .floor 26 9, c_ (.pjle 25 26 (pc + 8)), c_ (.pjle 0 0 (pc + 9)), .psub 26 25 31,
    .padd 24 21 23, .padd 27 24 26, .iload 28 24, .iload 29 27, .istore 24 29, .istore 27 28,
    .padd 30 19 23, .iload 33 30, .psub 34 0 33, .psub 34 34 31, .padd 35 29 31, .istore 34 35,
    c_ (.pset 36 4), .padd 36 36 29, .istore 36 33, c_ (.pinc 23), c_ (.pjle 0 0 pc) ]

def preRewB : List Instr := [ c_ (.pcopy 76 20), c_ (.pcopy 74 21) ]

def preMvB : List Instr :=
  [ c_ (.pcopy 40 20), c_ (.pcopy 41 21), c_ (.pset 45 4), .padd 45 45 18 ]

def preClrB : List Instr := [ c_ (.pcopy 76 19), c_ (.pcopy 73 20) ]

def cellsB : List Instr :=
  [ c_ (.pset 22 4), .padd 22 22 18, .padd 22 22 13, .padd 22 22 13, .istore 22 0,
    c_ (.pset 22 2), .istore 22 18, c_ (.pset 22 3), .istore 22 13 ]

noncomputable def dhB : List Instr :=
  [ .toReal 9 11, .log 9 9, c_ (.const 10 (1 / 2)), c_ (.mul 9 9 10), .exp 9 9,
    c_ (.pset 22 18), .pmul 22 22 18, .toReal 7 22, c_ (.div 7 7 2), .log 7 7,
    c_ (.const 10 6), c_ (.div 10 10 2), .log 10 10, .log 11 10, c_ (.const 12 (1 / 2)),
    c_ (.mul 11 11 12), .exp 11 11, c_ (.mul 7 7 11), c_ (.div 7 7 3), c_ (.mul 12 7 9),
    c_ (.mul 13 7 7), c_ (.add 12 12 13), c_ (.const 13 9216), c_ (.mul 12 13 12),
    c_ (.sub 12 0 12), .floor 24 12, .psub 24 0 24, .padd 24 11 24, c_ (.pset 22 1),
    .istore 22 24 ]

noncomputable def epB : List Instr :=
  [ .toReal 7 24, c_ (.mul 7 7 10), .log 7 7, c_ (.const 12 (1 / 2)), c_ (.mul 7 7 12),
    .exp 7 7, c_ (.mul 12 12 3), c_ (.div 12 12 7), c_ (.store 0 12), c_ (.store 31 0) ]

def regsR : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

noncomputable def resetRB (rs : List ℕ) : List Instr := rs.map fun r => c_ (.const r 0)

def ptrU : List ℕ :=
  [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
   34, 35, 36, 40, 41, 45, 60, 73, 74, 76, 78, 79, 80]

/-- The final preamble block: all registers back to `0`. -/
noncomputable def resetAllB : List Instr := resetRB regsR ++ resetB ptrU

/-- The preamble; its pieces start at the positions listed in `preP_parts`. -/
noncomputable def preP : List Instr :=
  initB ++ (sizeBB ++ ([c_ (.const 4 0), c_ (.pset 16 0)] ++ (sumB 22 ++
  ([.draw 6, c_ (.mul 6 6 4), c_ (.const 5 0), c_ (.pset 16 0)] ++ (drawLoopB 39 ++
  (nB 53 ++ (scratchB ++ (mvB 66 ++ (idxB ++ (arrB 76 ++ ([c_ (.pset 23 0)] ++
  (fyB 85 ++ (preRewB ++ (rewB 113 ++ (preMvB ++ (mvB 125 ++ (preClrB ++ (clrB 133 ++
  (cellsB ++ (dhB ++ (epB ++ resetAllB)))))))))))))))))))))

/-- The epilogue, starting at position `L`. -/
def epiB (L : ℕ) : List Instr :=
  [ c_ (.pset 70 1), c_ (.pset 71 2), c_ (.pset 72 3), .iload 73 1, .padd 74 1 70,
    .padd 75 73 73, .padd 75 75 74 ] ++ (trB (L + 7) ++
  [ .iload 76 70, .psub 1 1 70, .istore 1 76, .halt ])

noncomputable def LP : ℕ := 238 + progG.length

noncomputable def relProg : Program := preP ++ (progG.map (relo 238 LP) ++ epiB LP)

/-- The choices read from the tape. -/
noncomputable def chc (t : ℕ → unitInterval) (N j : ℕ) : ℕ := fyIdx (N - j) (t (1 + j))

/-- The image of the `j`-th vertex. -/
noncomputable def qv (t : ℕ → unitInterval) (N j : ℕ) : ℕ := fyArr (chc t N) (j + 1) j

/-- The invariant of the shuffle loop. -/
structure FyInv (t : ℕ → unitInterval) (vs : List ℕ) (N : ℕ) (S A : ℤ) (I0 : ℤ → ℤ) (i : ℕ)
    (I : ℤ → ℤ) : Prop where
  arr : ∀ x < N, I (A + x) = fyArr (chc t N) i x
  done : ∀ j (h : j < vs.length), j < i →
    I (-(vs[j] : ℤ) - 1) = qv t N j + 1 ∧ I (4 + qv t N j) = vs[j]
  zero : ∀ x < N, (∀ j < i, x ≠ qv t N j) → I (4 + x) = 0
  keep : ∀ z : ℤ, (z < 4 ∨ 4 + (N : ℤ) ≤ z) → (z < A ∨ A + N ≤ z) →
    (∀ v ∈ vs, z ≠ -(v : ℤ) - 1) → I z = I0 z

end NodeStableProj.ReleaseProg5
end

section
namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

noncomputable def M2 (ε δ : ℝ) : ℤ → ℝ := fun z => if 0 ≤ z then [ε, δ].getD z.toNat 0 else 0

def inL (D : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ)) : List ℤ := [(D : ℤ)] ++ graphCells vs es

structure Parts (P : Program) : Prop where
  p0 : At P 0 initB
  p7 : At P 7 sizeBB
  p20 : At P 20 [c_ (.const 4 0), c_ (.pset 16 0)]
  p22 : At P 22 (sumB 22)
  p35 : At P 35 [.draw 6, c_ (.mul 6 6 4), c_ (.const 5 0), c_ (.pset 16 0)]
  p39 : At P 39 (drawLoopB 39)
  p53 : At P 53 (nB 53)
  p57 : At P 57 scratchB
  p66 : At P 66 (mvB 66)
  p72 : At P 72 idxB
  p76 : At P 76 (arrB 76)
  p84 : At P 84 [c_ (.pset 23 0)]
  p85 : At P 85 (fyB 85)
  p111 : At P 111 preRewB
  p113 : At P 113 (rewB 113)
  p121 : At P 121 preMvB
  p125 : At P 125 (mvB 125)
  p131 : At P 131 preClrB
  p133 : At P 133 (clrB 133)
  p140 : At P 140 cellsB
  p149 : At P 149 dhB
  p179 : At P 179 epB
  p189 : At P 189 (resetRB regsR)
  p202 : At P 202 (resetB ptrU)

/-- The new label of a vertex. -/
noncomputable def psiT (t : ℕ → unitInterval) (vs : List ℕ) (N v : ℕ) : ℕ :=
  qv t N (vs.idxOf v) + 1

/-- The memory handed to the projection program. -/
structure PreOut (t : ℕ → unitInterval) (D Dh N : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (I : ℤ → ℤ) : Prop where
  ex : ∃ tbl : List ℕ, tbl.length = N ∧
    Agree D Dh N tbl (es.map (Prod.map (psiT t vs N) (psiT t vs N))) I ∧
    ∀ j (h : j < vs.length), tbl.getD (qv t N j) 0 = vs[j]

/-- The real registers after the size estimate. -/
structure Rg (ε δ : ℝ) (R : ℕ → ℝ) : Prop where
  r1 : R 1 = ε
  r2 : R 2 = δ
  r3 : R 3 = ε / 2
  out : ∀ r, r ∉ regsR → R r = 0

structure PgA (D n m : ℕ) (N : ℕ) (Pt : ℕ → ℤ) : Prop where
  p11 : Pt 11 = D
  p12 : Pt 12 = n
  p13 : Pt 13 = m
  p18 : Pt 18 = N
  p31 : Pt 31 = 1
  p32 : Pt 32 = 2
  out : ∀ r, r ∉ ptrU → Pt r = 0

end NodeStableProj.ReleaseProg5
end


