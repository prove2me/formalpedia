-- Prove2me | Definitions.hex_5b.hex_98.Def_MinDegST_ForestProgram
-- name    : MinDegST_ForestProgram
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T18:06:30.929131+00:00
-- url     : https://prove2.me/theorems/5b98b3b0-24a6-5f29-9d6f-69b4d9286b2f
-- title:
--   Program and data for merging two components of a feasible forest
-- statement:
--   Definitions used to prove Lemma 13.2. It contains a program in the structured register-machine language `MinDegST.RAM.Stmt` which parses a graph, a degree bound and a forest, runs the recording region procedure on every component of the forest, searches for a graph edge between two components with both ends in regions, reduces both ends and writes the new forest. It also defines the input layout, the hypotheses on the data of the graph and the components, and the invariants and frames of the program phases.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI); program and abstract data for Lemma 13.2

import Mathlib.Data.Finset.Card
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram

/-! The program of Lemma 13.2 and the hypotheses of its specification. -/

set_option autoImplicit false

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

/-- The input `[n, |es|, es, k, |fs|, fs]`. -/
def input13 (n k : ℕ) (es fs : List (ℕ × ℕ)) : List ℕ :=
  [n, es.length] ++ pairs es ++ [k, fs.length] ++ pairs fs

/-- The forest degree of `v` is at most `k`. -/
def slk (k : ℕ) (fs : List (ℕ × ℕ)) (v : ℕ) : Prop := (eadj fs v).length ≤ k

instance (k : ℕ) (fs : List (ℕ × ℕ)) : DecidablePred (slk k fs) := fun v => by
  unfold slk; infer_instance

/-- The graph `es` and the forest `fs` with its components, each rooted at a node `root v` with
parent codes `pr` and depths `dep`. -/
structure Data (n k : ℕ) (es fs : List (ℕ × ℕ)) (Cmp : ℕ → Finset ℕ) (root pr dep : ℕ → ℕ)
    (path : ℕ → ℕ → Finset ℕ) : Prop where
  es_lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n
  fs_lt : ∀ e ∈ fs, e.1 < n ∧ e.2 < n
  k_lt : k < n
  n_le : n ≤ es.length + 1
  fs_le : fs.length ≤ n
  self : ∀ v < n, v ∈ Cmp v
  cmp_lt : ∀ v < n, ∀ u ∈ Cmp v, u < n
  cmp_eq : ∀ v < n, ∀ u ∈ Cmp v, Cmp u = Cmp v ∧ root u = root v
  tree : ∀ v < n, IsRooted (Cmp v) (root v) pr dep
  pr_root : ∀ v < n, pr (root v) = 0
  pfun : ∀ v < n, IsPathFun (Cmp v) pr path
  pr_le : ∀ v < n, pr v ≤ n
  dep_le : ∀ v < n, dep v ≤ n
  fl_nodup : ∀ v < n, (eadj fs v).Nodup
  fl_mem : ∀ v < n, ∀ w, w ∈ eadj fs v ↔ (w ∈ Cmp v ∧ pr w = v + 1) ∨ pr v = w + 1
  /-- Once every component is closed, some graph edge joins two components with both ends in
  regions. -/
  good : ∀ Q : ℕ → Finset (Finset ℕ),
    (∀ v < n, Outcome (eadj es) path (MinDegST.Reg.init (Cmp v) (slk k fs)) (Q (root v))) →
    ∃ e ∈ es, e.2 ∉ Cmp e.1 ∧ (∃ R ∈ Q (root e.1), e.1 ∈ R) ∧ ∃ R ∈ Q (root e.2), e.2 ∈ R

/-! ## The program

Registers: `130` the current vertex, `131` the number of components found, `132, 133` the address
and the number of the graph edges, `136 … 146` the search, `150, 151` the chosen edge. -/

def parse13 : Stmt :=
  .seq (.add 27 1 3) <| .seq (.add 27 27 3) <| .seq (.load 26 27) <| .seq (.copy 133 26) <|
  .seq (.add 27 27 3) <| .seq (.copy 132 27) <| .seq (.const 28 0) <|
  .seq (.whilelt 28 26 gedgeBody) <|
  .seq (.load 24 27) <| .seq (.add 27 27 3) <| .seq (.load 26 27) <| .seq (.add 27 27 3) <|
  .seq (.copy 112 26) <| .seq (.copy 111 27) <| .seq (.const 28 0) (.whilelt 28 26 fdegBody)

/-- The region procedure with records on the component of the vertex `R130`. -/
def compBody : Stmt :=
  .seq (.add 131 131 3) <| .seq (.copy 20 131) <| .seq (.copy 25 130) <| .seq (.const 26 0) <|
  .seq bfs <| .seq initCov rprocess

def outerBody : Stmt :=
  .seq (.add 134 8 130) <| .seq (.load 135 134) <| .seq (.ifle 135 19 compBody .skip)
    (.add 130 130 3)

def outer : Stmt := .seq (.const 130 0) <| .seq (.const 131 0) (.whilelt 130 2 outerBody)

def choose : Stmt := .seq (.copy 150 140) <| .seq (.copy 151 141) (.const 138 1)

def both : Stmt :=
  .seq (.add 144 11 140) <| .seq (.load 144 144) <|
  .ifle 144 19 .skip (.seq (.add 145 11 141) <| .seq (.load 145 145) (.ifle 145 19 .skip choose))

def test : Stmt :=
  .seq (.add 142 8 140) <| .seq (.load 142 142) <| .seq (.add 143 8 141) <| .seq (.load 143 143) <|
  .ifle 142 143 (.ifle 143 142 .skip both) both

def searchBody : Stmt :=
  .seq (.load 140 137) <| .seq (.add 137 137 3) <| .seq (.load 141 137) <|
  .seq (.add 137 137 3) <| .seq (.ifle 138 19 test .skip) (.add 136 136 3)

def search : Stmt :=
  .seq (.const 136 0) <| .seq (.copy 137 132) <| .seq (.const 138 0) (.whilelt 136 133 searchBody)

def push2 : Stmt := .seq (.add 146 105 121) <| .seq (.store 146 151) (.add 121 121 3)

def appendE : Stmt :=
  .seq (.store 22 150) <| .seq (.add 22 22 3) <| .seq (.store 22 151) (.add 22 22 3)

/-- Reduce both ends of the chosen edge and write the new forest. -/
def out13 : Stmt :=
  .seq (.copy 110 150) <| .seq redInit <| .seq (.whilelt 120 121 redNode) <| .seq push2 <|
  .seq (.whilelt 120 121 redNode) <| .seq edges <| .seq appendE fin

def main13 : Stmt :=
  .seq setup <| .seq parse13 <| .seq alloc <| .seq outer <| .seq search out13

def prog13 : Stmt := .seq relocate (.seq main13 writeOut)

/-! ## Invariants and frames of the phases -/

/-- Registers kept by the parsing. -/
def PK (n H0 : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, a ≠ 21 → (a < 24 ∨ 40 ≤ a) → (a < 80 ∨ 84 ≤ a) → a ≠ 111 → a ≠ 112 → a ≠ 132 → a ≠ 133 →
    (a < H0 ∨ H0 + 3 * n ≤ a) → a < H0 + 15 * n + 8 → σ' a = σ a

/-- The static memory during the loop over the components. -/
structure Glob (n k H0 W : ℕ) (es fs : List (ℕ × ℕ)) (σ : Regs) : Prop where
  cn : Const n H0 k σ
  g : ∀ v < n, LList σ (H0 + 15 * n + 8) W (σ (H0 + v)) (eadj es v)
  f : ∀ v < n, LList σ (H0 + 15 * n + 8) W (σ (H0 + n + v)) (eadj fs v)
  d : ∀ v < n, σ (H0 + 2 * n + v) = ((eadj fs v).length : ℤ)
  r100 : σ 100 = (W : ℤ)
  r101 : σ 101 = ((W + n : ℕ) : ℤ)
  r102 : σ 102 = ((W + 2 * n : ℕ) : ℤ)

/-- Cells the loop does not touch. -/
def Keep (n H0 W : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a < 20 ∨ a = 24 ∨
      (90 ≤ a ∧ a ≠ 103 ∧ a ≠ 130 ∧ a ≠ 131 ∧ a ≠ 134 ∧ a ≠ 135)) →
    (a < H0 + 3 * n ∨ H0 + 15 * n ≤ a) → (a < W ∨ W + 3 * n ≤ a) → σ' a = σ a

/-- The state of the loop: `st v` is the number of the component of `v` once it has been
processed, `0` before; `QC v` is its family of regions. -/
structure Inv (V n k H0 W : ℕ) (es fs : List (ℕ × ℕ)) (Cmp : ℕ → Finset ℕ) (pr : ℕ → ℕ)
    (path : ℕ → ℕ → Finset ℕ) (σ : Regs) (j : ℕ) (st : ℕ → ℕ)
    (QC : ℕ → Finset (Finset ℕ)) : Prop where
  glob : Glob n k H0 W es fs σ
  stm : ∀ v < n, σ (H0 + 3 * n + v) = (st v : ℤ)
  stle : ∀ v < n, st v ≤ j
  closed : ∀ v < n, st v ≠ 0 → ∀ u < n, (st u = st v ↔ u ∈ Cmp v)
  fresh : ∀ v < n, st v = 0 → σ (H0 + 6 * n + v) = 0
  res : ∀ v < n, st v ≠ 0 →
    Outcome (eadj es) path (MinDegST.Reg.init (Cmp v) (slk k fs)) (QC v) ∧
    Hist (eadj es) path pr (MinDegST.Reg.init (Cmp v) (slk k fs)) (rd σ W) (rd σ (W + n))
      (rd σ (W + 2 * n)) (QC v) ∧
    (∀ u ∈ Cmp v, QC u = QC v) ∧
    0 ≤ σ (H0 + 6 * n + v) ∧ (σ (H0 + 6 * n + v) ≠ 0 ↔ ∃ R ∈ QC v, v ∈ R)
  nn : ∀ a, W ≤ a → a < W + 3 * n → 0 ≤ σ a

/-- The layout of the arrays. -/
structure Sizes (V n H0 W : ℕ) (es fs : List (ℕ × ℕ)) : Prop where
  base : 256 ≤ H0
  lo : H0 + 15 * n + 8 ≤ W
  hiV : H0 + 16 * n + 100 ≤ V
  hi : W + 3 * n ≤ V
  deg : 2 * fs.length ≤ V
  kV : n ≤ V

/-- The work paid for the vertex `v`. -/
def wt (n : ℕ) (es fs : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  25 * (eadj fs v).length + pw n (eadj es) v + 2 * mc n + 100

/-- The edge `e` joins two components and both ends are covered. -/
def GoodE (st : ℕ → ℕ) (u : ℕ → ℤ) (e : ℕ × ℕ) : Prop :=
  st e.1 ≠ st e.2 ∧ 0 < u e.1 ∧ 0 < u e.2

/-- The hypotheses of the search. -/
structure SPre (n V H0 P : ℕ) (es : List (ℕ × ℕ)) (st : ℕ → ℕ) (u : ℕ → ℤ) (σ : Regs) : Prop where
  r3 : σ 3 = ((1 : ℕ) : ℤ)
  r8 : σ 8 = ((H0 + 3 * n : ℕ) : ℤ)
  r11 : σ 11 = ((H0 + 6 * n : ℕ) : ℤ)
  r19 : σ 19 = ((0 : ℕ) : ℤ)
  base : 256 ≤ P
  top : P + 2 * es.length ≤ H0
  bound : H0 + 16 * n + 2 * es.length + 100 ≤ V
  inp : Seg σ P (pairs es)
  stm : ∀ v < n, σ (H0 + 3 * n + v) = (st v : ℤ)
  um : ∀ v < n, σ (H0 + 6 * n + v) = u v
  lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n

/-- Only the registers of the search change. -/
def SKeep (σ σ' : Regs) : Prop := ∀ a, (a < 136 ∨ 152 ≤ a) → σ' a = σ a

/-- The memory read by the output phase. -/
structure OPre (n H0 V W k P a b : ℕ) (X Y A : ℕ → ℕ) (fs : List (ℕ × ℕ)) (σ : Regs) : Prop where
  base : 256 ≤ H0
  lo : H0 + 15 * n + 8 ≤ W
  hi : W + 8 * n + 2 * fs.length + 100 ≤ V
  deg : 2 * fs.length ≤ V
  m_le : fs.length ≤ n
  lt : ∀ e ∈ fs, e.1 < n ∧ e.2 < n
  a_lt : a < n
  b_lt : b < n
  pbase : 256 ≤ P
  ptop : P + 2 * fs.length ≤ H0
  r3 : σ 3 = ((1 : ℕ) : ℤ)
  r7 : σ 7 = ((H0 + 2 * n : ℕ) : ℤ)
  r24 : σ 24 = (k : ℤ)
  r100 : σ 100 = (W : ℤ)
  r101 : σ 101 = ((W + n : ℕ) : ℤ)
  r102 : σ 102 = ((W + 2 * n : ℕ) : ℤ)
  r104 : σ 104 = ((W + 3 * n : ℕ) : ℤ)
  r105 : σ 105 = ((W + 4 * n : ℕ) : ℤ)
  r106 : σ 106 = ((W + 5 * n : ℕ) : ℤ)
  r111 : σ 111 = (P : ℤ)
  r112 : σ 112 = (fs.length : ℤ)
  r150 : σ 150 = (a : ℤ)
  r151 : σ 151 = (b : ℤ)
  inp : Seg σ P (pairs fs)
  d : ∀ v < n, σ (H0 + 2 * n + v) = ((eadj fs v).length : ℤ)
  del : ∀ v < n, σ (W + 3 * n + v) = 0

end MinDegST.F13


