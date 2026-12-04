-- Prove2me | Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram
-- name    : MinDegST_ReductionProgram
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T17:28:18.939353+00:00
-- url     : https://prove2.me/theorems/239b366c-aca0-591a-8fd7-a6d217a4c7d3
-- title:
--   Program and data for the degree reduction inside a reducible region
-- statement:
--   Definitions used to prove Lemma 14.4. It contains a program in the structured register-machine language `MinDegST.RAM.Stmt` which parses the local data of a region, reruns the region-merging procedure while recording for each newly covered node the edge that covered it, reduces the degree of a chosen node by swaps following these records, and writes the swapped edges. It also defines the abstract history of the merging procedure with its records, the tree of nodes reduced when one node is reduced, the hypotheses on the local data, and the input and output layouts.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI); program and abstract data for Lemma 14.4

import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram

/-! The degree-reduction program of Lemma 14.4 and the abstract history of the region procedure
with its records. -/

set_option autoImplicit false

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

/-! ## The region procedure with records

For each node covered by a merge step along the edge `x y` we store `x`, `y` and a neighbour of
the node on the tree path from `x` to `y`: at `W + v`, `W + n + v`, `W + 2n + v`
(`R100, R101, R102` hold the three bases). -/

def recw : Stmt :=
  .seq (.add 103 100 61) <| .seq (.store 103 50) <| .seq (.add 103 101 61) <|
  .seq (.store 103 51) <| .seq (.add 103 102 61) (.store 103 60)

def rcover : Stmt := .seq cover recw

def rmstep : Stmt :=
  .seq pickDeep <| .seq (.add 61 9 60) <| .seq (.load 61 61) <| .seq (.sub 61 61 3) <|
  .seq (.add 62 11 61) <| .seq (.load 63 62) <| .seq (.ifle 63 19 rcover .skip) <|
  .seq (.copy 42 61) <| .seq find union

def rmergeBody : Stmt :=
  .seq (.copy 42 50) <| .seq find <| .seq (.copy 53 42) <| .seq (.copy 42 51) <| .seq find <|
  .seq (.copy 54 42) <| .ifle 53 54 (.ifle 54 53 (.const 52 0) rmstep) rmstep

def rmerge : Stmt := .seq (.const 52 1) (.whilelt 19 52 rmergeBody)

def rscanBody : Stmt :=
  .seq (.load 74 73) <| .seq (.add 75 8 74) <| .seq (.load 76 75) <|
  .seq (.ifle 76 20 (.ifle 20 76
    (.seq (.add 75 11 74) <| .seq (.load 76 75) <|
      .ifle 76 19 .skip (.seq (.copy 50 72) <| .seq (.copy 51 74) rmerge)) .skip) .skip) <|
  .seq (.add 75 73 3) (.load 73 75)

def rprocBody : Stmt :=
  .seq (.add 72 15 71) <| .seq (.load 72 72) <| .seq (.add 73 5 72) <| .seq (.load 73 73) <|
  .seq (.whilelt 19 73 rscanBody) (.add 71 71 3)

def rprocess : Stmt := .seq (.const 71 0) (.whilelt 71 41 rprocBody)

/-! ## Parsing -/

def vbody : Stmt :=
  .seq (.load 33 27) <| .seq (.add 27 27 3) <| .seq (.load 35 27) <| .seq (.add 27 27 3) <|
  .seq (.add 36 7 33) <| .seq (.store 36 35) (.add 28 28 3)

def parse : Stmt :=
  .seq (.add 27 1 3) <| .seq (.add 27 27 3) <| .seq (.load 114 27) <| .seq (.add 27 27 3) <|
  .seq (.load 110 27) <| .seq (.add 27 27 3) <| .seq (.load 26 27) <| .seq (.add 27 27 3) <|
  .seq (.load 115 27) <| .seq (.const 28 0) <| .seq (.whilelt 28 26 vbody) <|
  .seq (.load 26 27) <| .seq (.add 27 27 3) <| .seq (.const 28 0) <|
  .seq (.whilelt 28 26 gedgeBody) <| .seq (.load 26 27) <| .seq (.add 27 27 3) <|
  .seq (.copy 112 26) <| .seq (.copy 111 27) <| .seq (.const 28 0) <|
  .seq (.whilelt 28 26 fedgeBody) <| .seq (.copy 24 114) (.copy 25 115)

/-- The bases `W, W+n, W+2n, W+3n` (deleted marks), `W+4n` (work list), `W+5n` (output). -/
def alloc : Stmt :=
  .seq (.copy 100 21) <| .seq (.add 101 100 2) <| .seq (.add 102 101 2) <|
  .seq (.add 104 102 2) <| .seq (.add 105 104 2) <| .seq (.add 106 105 2) <|
  .seq (.const 26 0) (.const 20 1)

/-! ## The reduction -/

def redSwap : Stmt :=
  .seq (.add 123 100 122) <| .seq (.load 125 123) <| .seq (.add 123 101 122) <|
  .seq (.load 126 123) <| .seq (.add 123 102 122) <| .seq (.load 127 123) <|
  .seq (.add 123 104 122) <| .seq (.add 127 127 3) <| .seq (.store 123 127) <|
  .seq (.store 22 125) <| .seq (.add 22 22 3) <| .seq (.store 22 126) <| .seq (.add 22 22 3) <|
  .seq (.add 123 105 121) <| .seq (.store 123 125) <| .seq (.add 121 121 3) <|
  .seq (.add 123 105 121) <| .seq (.store 123 126) (.add 121 121 3)

def redNode : Stmt :=
  .seq (.add 123 105 120) <| .seq (.load 122 123) <| .seq (.add 123 7 122) <|
  .seq (.load 124 123) <| .seq (.ifle 124 24 .skip redSwap) (.add 120 120 3)

def redInit : Stmt :=
  .seq (.store 105 110) <| .seq (.const 120 0) <| .seq (.const 121 1) (.add 22 106 3)

def reduce : Stmt := .seq redInit (.whilelt 120 121 redNode)

def keepEdge : Stmt :=
  .seq (.store 22 125) <| .seq (.add 22 22 3) <| .seq (.store 22 126) (.add 22 22 3)

def eTest : Stmt :=
  .seq (.add 123 104 126) <| .seq (.load 127 123) <| .seq (.add 124 125 3)
  (.ifle 127 124 (.ifle 124 127 .skip keepEdge) keepEdge)

def eBody : Stmt :=
  .seq (.load 125 111) <| .seq (.add 111 111 3) <| .seq (.load 126 111) <|
  .seq (.add 111 111 3) <| .seq (.add 123 104 125) <| .seq (.load 127 123) <|
  .seq (.add 124 126 3) <|
  .seq (.ifle 127 124 (.ifle 124 127 .skip eTest) eTest) (.add 113 113 3)

def edges : Stmt := .seq (.const 113 0) (.whilelt 113 112 eBody)

def fin : Stmt :=
  .seq (.sub 123 22 106) <| .seq (.sub 123 123 3) <| .seq (.store 106 123) (.copy 1 106)

def main : Stmt :=
  .seq setup <| .seq parse <| .seq alloc <| .seq bfs <| .seq initCov <| .seq (.ifle 31 20 .skip rprocess) <|
  .seq reduce <| .seq edges fin

def prog : Stmt := .seq relocate (.seq main writeOut)

/-! ## The history -/

/-- The record of `v`, stored by the merge step along `x y`. -/
def NbrRec (pr : ℕ → ℕ) (path : ℕ → ℕ → Finset ℕ) (X Y A : ℕ → ℕ) (x y v : ℕ) : Prop :=
  X v = x ∧ Y v = y ∧ A v ∈ path x y ∧ (pr v = A v + 1 ∨ pr (A v) = v + 1)

/-- The region procedure from `Q0`, every newly covered node carrying the record of its step. -/
inductive Hist (adj : ℕ → List ℕ) (path : ℕ → ℕ → Finset ℕ) (pr : ℕ → ℕ)
    (Q0 : Finset (Finset ℕ)) (X Y A : ℕ → ℕ) : Finset (Finset ℕ) → Prop
  | init : Hist adj path pr Q0 X Y A Q0
  | step (Q : Finset (Finset ℕ)) (x y : ℕ) (R₁ R₂ : Finset ℕ) :
      Hist adj path pr Q0 X Y A Q → R₁ ∈ Q → R₂ ∈ Q → R₁ ≠ R₂ → x ∈ R₁ → y ∈ R₂ → y ∈ adj x →
      (∀ v ∈ path x y, (∀ R ∈ Q, v ∉ R) → NbrRec pr path X Y A x y v) →
      Hist adj path pr Q0 X Y A
        (insert (merged Q (path x y)) (Q.filter fun R => ¬ (R ∩ path x y).Nonempty))

/-- The nodes reduced when `w` is reduced. -/
inductive RTree (slk : ℕ → Prop) (X Y : ℕ → ℕ) : ℕ → List ℕ → Prop
  | leaf (w : ℕ) : slk w → RTree slk X Y w [w]
  | node (w : ℕ) (Zx Zy : List ℕ) : ¬ slk w → RTree slk X Y (X w) Zx → RTree slk X Y (Y w) Zy →
      RTree slk X Y w (w :: (Zx ++ Zy))

/-- A record array read from the registers. -/
def rd (σ : Regs) (b v : ℕ) : ℕ := (σ (b + v)).toNat

/-- Only registers `41 … 70` and `103`, the union-find cells of nodes of `T`, the cover queue and
the three record arrays change. -/
def RFrame (n H0 W : ℕ) (T : Finset ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a < 41 ∨ 71 ≤ a) → a ≠ 103 →
    (∀ v ∈ T, a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v) →
    (a < H0 + 10 * n ∨ H0 + 11 * n ≤ a) →
    (∀ v ∈ T, a ≠ W + v ∧ a ≠ W + n + v ∧ a ≠ W + 2 * n + v) → σ' a = σ a

/-- The record arrays lie above the other arrays. -/
structure WReg (n H0 V W : ℕ) (σ : Regs) : Prop where
  lo : H0 + 15 * n + 8 ≤ W
  hi : W + 3 * n ≤ V
  r100 : σ 100 = (W : ℤ)
  r101 : σ 101 = ((W + n : ℕ) : ℤ)
  r102 : σ 102 = ((W + 2 * n : ℕ) : ℤ)

/-! ## The input -/

/-- `[n, k, u, |vs|]`, then `v, dF v` for the nodes of `vs`, then `|gs|`, the pairs of `gs`,
`|fs|` and the pairs of `fs`. -/
def input4 (n k u : ℕ) (vs : List ℕ) (dF : ℕ → ℕ) (gs fs : List (ℕ × ℕ)) : List ℕ :=
  [n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++ [gs.length] ++ pairs gs ++
    [fs.length] ++ pairs fs

/-! ## Output -/

/-- The output pair of a reduced node. -/
def adds (slk : ℕ → Prop) [DecidablePred slk] (X Y : ℕ → ℕ) (D : List ℕ) : List (ℕ × ℕ) :=
  (D.filter fun v => ¬ slk v).map fun v => (X v, Y v)

/-- The forest edge `e` has been deleted. -/
def Deleted (dl : ℕ → ℕ) (e : ℕ × ℕ) : Prop := dl e.1 = e.2 + 1 ∨ dl e.2 = e.1 + 1

instance (dl : ℕ → ℕ) : DecidablePred (Deleted dl) := fun _ => by unfold Deleted; infer_instance

def kept (dl : ℕ → ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) := es.filter fun e => ¬ Deleted dl e

/-! ## The hypotheses -/

/-- The hypotheses on the local data of a region. -/
structure Loc (n k u r : ℕ) (vs : List ℕ) (pr dep dF : ℕ → ℕ) (gs fs : List (ℕ × ℕ))
    (path : ℕ → ℕ → Finset ℕ) : Prop where
  nodup : vs.Nodup
  head : ∃ tl, vs = r :: tl
  lt : ∀ v ∈ vs, v < n
  k_le : k ≤ n
  tree : IsRooted vs.toFinset r pr dep
  pr_root : pr r = 0
  pr_le : ∀ v ∈ vs, pr v ≤ n
  dep_le : ∀ v ∈ vs, dep v ≤ n
  pfun : IsPathFun vs.toFinset pr path
  dF_le : ∀ v ∈ vs, dF v ≤ n
  gs_mem : ∀ e ∈ gs, e.1 ∈ vs ∧ e.2 ∈ vs
  fs_mem : ∀ e ∈ fs, e.1 ∈ vs ∧ e.2 ∈ vs
  fl_nodup : ∀ v ∈ vs, (eadj fs v).Nodup
  fl_mem : ∀ v ∈ vs, ∀ w, w ∈ eadj fs v ↔ (w ∈ vs ∧ pr w = v + 1) ∨ pr v = w + 1
  covered : ∀ Q, Outcome (eadj gs) path (init vs.toFinset (fun v => dF v ≤ k)) Q → ∃ R ∈ Q, u ∈ R

/-- The deletion mark of `v` after the nodes of `D` have been reduced. -/
def mark (slk : ℕ → Prop) [DecidablePred slk] (A : ℕ → ℕ) (D : List ℕ) (v : ℕ) : ℕ :=
  if v ∈ D ∧ ¬ slk v then A v + 1 else 0

end MinDegST.Red

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Memory invariants of the parser and of the region procedure -/

/-- The work for the node `v`. -/
def pw (n : ℕ) (adj : ℕ → List ℕ) (v : ℕ) : ℕ := (adj v).length * (mc n + 30) + 20

/-- The state of the main loop: a union-find state reachable from the initial regions. -/
structure PState (n H0 : ℕ) (T : Finset ℕ) (pr dep : ℕ → ℕ) (adj : ℕ → List ℕ)
    (path : ℕ → ℕ → Finset ℕ) (Q0 : Finset (Finset ℕ)) (σ : Regs) (cov : Finset ℕ)
    (up rep sz top : ℕ → ℕ) (qc : List ℕ) : Prop where
  uf : UF T pr cov up rep sz top
  mem : UMem n H0 T pr dep σ cov up sz top qc
  reach : Relation.ReflTransGen (Step adj path) Q0 (fam cov rep)

/-- The two families of lists in memory: `g` (graph) with heads at `H0`, `f` (forest) with heads
at `H0 + n`, in the heap `[H0 + 15n + 8, free)`. -/
structure Heap (n H0 free : ℕ) (g f : ℕ → List ℕ) (σ : Regs) : Prop where
  r21 : σ 21 = (free : ℤ)
  lo : H0 + 15 * n + 8 ≤ free
  g : ∀ v < n, LList σ (H0 + 15 * n + 8) free (σ (H0 + v)) (g v)
  f : ∀ v < n, LList σ (H0 + 15 * n + 8) free (σ (H0 + n + v)) (f v)

/-- Facts about the layout during parsing. -/
structure Lay (V n H0 B Len : ℕ) (I : List ℕ) (σ : Regs) : Prop where
  base : 128 ≤ B
  h0 : H0 = B + Len + 32
  bound : H0 + 16 * n + 2 * Len + 100 ≤ V
  len : I.length = Len
  seg : Seg σ (B + 1) I
  r3 : σ 3 = ((1 : ℕ) : ℤ)
  r5 : σ 5 = (H0 : ℤ)
  r6 : σ 6 = ((H0 + n : ℕ) : ℤ)
  r7 : σ 7 = ((H0 + 2 * n : ℕ) : ℤ)

end MinDegST.Reg

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

/-! ## Invariants and frames of the subroutines -/

/-- The history for the family of the union-find state, with the records read from `σ`. -/
def HistM (adj : ℕ → List ℕ) (path : ℕ → ℕ → Finset ℕ) (pr : ℕ → ℕ) (Q0 : Finset (Finset ℕ))
    (n W : ℕ) (σ : Regs) (cov : Finset ℕ) (rep : ℕ → ℕ) : Prop :=
  Hist adj path pr Q0 (rd σ W) (rd σ (W + n)) (rd σ (W + 2 * n)) (fam cov rep) ∧
    ∀ a, W ≤ a → a < W + 3 * n → 0 ≤ σ a

/-- Only registers `41 … 76` and `103`, the union-find cells of nodes of `T`, the cover queue and
the record arrays change. -/
def RPFrame (n H0 W : ℕ) (T : Finset ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, (a < 41 ∨ 77 ≤ a) → a ≠ 103 →
    (∀ v ∈ T, a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v) →
    (a < H0 + 10 * n ∨ H0 + 11 * n ≤ a) →
    (∀ v ∈ T, a ≠ W + v ∧ a ≠ W + n + v ∧ a ≠ W + 2 * n + v) → σ' a = σ a

/-- Registers kept by the parsing: all but `21, 24 … 39, 80 … 83, 110 … 115`, the list heads, the
degree array and the heap. -/
def QKeep (n H0 : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, a ≠ 21 → (a < 24 ∨ 40 ≤ a) → (a < 80 ∨ 84 ≤ a) → (a < 110 ∨ 116 ≤ a) →
    (a < H0 ∨ H0 + 3 * n ≤ a) → a < H0 + 15 * n + 8 → σ' a = σ a

structure RedPre (n H0 V W k u : ℕ) (σ : Regs) : Prop where
  base : 128 ≤ H0
  lo : H0 + 15 * n + 8 ≤ W
  hi : W + 8 * n + 100 ≤ V
  r3 : σ 3 = ((1 : ℕ) : ℤ)
  r7 : σ 7 = ((H0 + 2 * n : ℕ) : ℤ)
  r24 : σ 24 = (k : ℤ)
  r100 : σ 100 = (W : ℤ)
  r101 : σ 101 = ((W + n : ℕ) : ℤ)
  r102 : σ 102 = ((W + 2 * n : ℕ) : ℤ)
  r104 : σ 104 = ((W + 3 * n : ℕ) : ℤ)
  r105 : σ 105 = ((W + 4 * n : ℕ) : ℤ)
  r106 : σ 106 = ((W + 5 * n : ℕ) : ℤ)
  r110 : σ 110 = (u : ℤ)

/-- Cells untouched by the reduction. -/
def RedKeep (n W : ℕ) (σ σ' : Regs) : Prop :=
  ∀ a, a ≠ 22 → (a < 120 ∨ 128 ≤ a) → a < W + 3 * n → σ' a = σ a

structure EPre (n V D P m : ℕ) (dl : ℕ → ℕ) (es : List (ℕ × ℕ)) (σ : Regs) : Prop where
  r3 : σ 3 = ((1 : ℕ) : ℤ)
  r104 : σ 104 = (D : ℤ)
  r112 : σ 112 = (m : ℤ)
  len : es.length = m
  lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n
  inp : Seg σ P (pairs es)
  del : ∀ v < n, σ (D + v) = (dl v : ℤ)
  dl_le : ∀ v < n, dl v ≤ n

end MinDegST.Red


