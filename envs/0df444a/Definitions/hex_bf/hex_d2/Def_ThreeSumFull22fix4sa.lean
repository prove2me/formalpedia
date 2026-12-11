-- Prove2me | Definitions.hex_bf.hex_d2.Def_ThreeSumFull22fix4sa
-- name    : ThreeSumFull22fix4sa
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:30:56.280666+00:00
-- url     : https://prove2.me/theorems/bfd29be7-9fc7-53fe-8287-983414a44a9a
-- title:
--   ThreeSumFull22fix4sa
-- statement:
--   ThreeSumFull22fix4sa is a chunk of the three-sum development, importing the published server module Def_ThreeSumFull21fix4t7a and Mathlib. It gives the next monolith unit of the three-sum development in the full-closure chain. $$\mathrm{section}$$ The units are preserved verbatim from the keeper development modulo the scrub recorded below. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_ThreeSumFull21fix4t7a (job 9b2a92c1 PUBLISHED run450); scrubbed successor of keeper 22fix4s per fullclosure_lane/report-22fix4sscrub.md (23 maxHeartbeats forms found, 22 removed, exactly one byte-identical set_option maxHeartbeats 1800000 restored where removal failed whnf timeout, t6b/t6c precedent; synthInstance zero); own EXIT0 genuine Built pinned v4.33.1.

import Definitions.hex_18.hex_c0.Def_ThreeSumFull21fix4t7a
import Mathlib
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.DivMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log

set_option autoImplicit false

section
/-! unit: Submission.ThreeSumApsp.Programs.Tasks (from Submission/Submission/ThreeSumApsp/Programs/Tasks.lean) -/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# The problems of the paper as tasks

* The problems for Section 3.4 have a size and a bound (`Task`).
* The problems of Theorem 5 and of Section 3.1 have the parameters `N`, `D`, `w` and `U` (`TaskN`).
  The calling convention is the same: sizes, the bound, the addresses of the arrays, the address of
  the output, and the free pointer last.  The three tasks: the wanted entries of a thin matrix
  product (`thinTask`; Theorem 5 and Corollary 26), #Lop-AE-SparseTri (`lopCountTask`;
  Definition 14) and Lop-AE-SparseTri (`lopDetectTask`; Definition 13).  All three have the same
  instances (`ThinInst`).
* What "solved in time `T`" means for them: `ThinSolvedIn`, `LopSolvedIn`.
-/


open ThreeSumApsp

namespace ThreeSumApsp

-- cont-8 closure inline (verbatim from Submission/PaperStatements.lean namespace ThreeSumApsp; chunk_22 Tasks unit uses these PS names; do NOT co-import with a PaperStatements pack):
def Convolution3SUM {R : Type} [Add R] {N : ℕ} (x : Fin N → R) : Prop :=
  ∃ (i j : Fin N) (h : i.val + j.val < N), x i + x j = x ⟨i.val + j.val, h⟩

def walkEnd {n : ℕ} : Fin n → List (Fin n) → Fin n
  | i, [] => i
  | _, j :: rest => walkEnd j rest

def walkWeight {R : Type} [Add R] [Zero R] {n : ℕ} (w : Fin n → Fin n → WithTop R) :
    Fin n → List (Fin n) → WithTop R
  | _, [] => 0
  | i, j :: rest => w i j + walkWeight w j rest

def NoNegativeCycle {R : Type} [Add R] [Zero R] [LE R] {n : ℕ} (w : Fin n → Fin n → WithTop R) :
    Prop :=
  ∀ (i : Fin n) (rest : List (Fin n)), walkEnd i rest = i → 0 ≤ walkWeight w i rest

def IsDistanceMatrix {R : Type} [Add R] [Zero R] [Preorder R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R) (d : Fin n → Fin n → WithTop R) : Prop :=
  ∀ i j, IsLeast {x | ∃ rest : List (Fin n), walkEnd i rest = j ∧ walkWeight w i rest = x} (d i j)

abbrev ThreeSum {n : ℕ} (x : Fin n → ℤ) : Prop := EndStatement.ThreeSum.yes x

end ThreeSumApsp

namespace ThreeSumApsp.Spec

def TriangleInstance.S {R : Type} [Add R] {n : ℕ} (T : TriangleInstance R n) (a b c : Fin n) : R :=
  T.wAB a b + T.wBC b c + T.wAC a c

def TriangleInstance.IsZeroTriangle {R : Type} [Add R] [Zero R] {n : ℕ} (T : TriangleInstance R n) (a b c : Fin n) :
    Prop :=
  T.S a b c = 0

def TriangleInstance.HasZeroTriangle {R : Type} [Add R] [Zero R] {n : ℕ} (T : TriangleInstance R n) : Prop :=
  ∃ a b c : Fin n, T.IsZeroTriangle a b c

def TriangleInstance.HasNegativeTriangle {R : Type} [Add R] [Zero R] [LT R] {n : ℕ}
    (T : TriangleInstance R n) : Prop :=
  ∃ a b c : Fin n, T.S a b c < 0

end ThreeSumApsp.Spec

namespace Light

open ThreeSumApsp.Spec

/-! ## The problems for Section 3.4 -/

/-- Three `n × n` matrices of weights in the memory. -/
structure TriInst : Type where
  n : ℕ
  U : ℕ
  ab : ℕ
  bc : ℕ
  ac : ℕ
  AB : List ℤ
  BC : List ℤ
  AC : List ℤ

/-- The three matrices lie below the free pointer, and their entries are bounded by `U`. -/
structure TriInst.Pre (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  U_pos : 1 ≤ x.U
  lenAB : x.AB.length = x.n * x.n
  lenBC : x.BC.length = x.n * x.n
  lenAC : x.AC.length = x.n * x.n
  segAB : Seg μ x.ab x.AB
  segBC : Seg μ x.bc x.BC
  segAC : Seg μ x.ac x.AC
  leAB : AbsLe x.AB x.U
  leBC : AbsLe x.BC x.U
  leAC : AbsLe x.AC x.U
  belowAB : x.ab + x.n * x.n ≤ fr
  belowBC : x.bc + x.n * x.n ≤ fr
  belowAC : x.ac + x.n * x.n ≤ fr

/-- An instance stays where it is if no cell below the free pointer changes. -/
theorem TriInst.Pre.keep {x : TriInst} {μ μ' : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr)
    (hs : Kept μ μ' fr) : x.Pre μ' fr := by
  (obtain ⟨⟩ := id h; )
  exact { h with segAB := h.segAB.keep (fun b hb => hs b (by obtain ⟨h1, h2⟩ := hb; omega)), segBC := h.segBC.keep (fun b hb => hs b (by obtain ⟨h1, h2⟩ := hb; omega)), segAC := h.segAC.keep (fun b hb => hs b (by obtain ⟨h1, h2⟩ := hb; omega)) }

/-- The free pointer may grow. -/
theorem TriInst.Pre.mono {x : TriInst} {μ : ℕ → ℤ} {fr fr' : ℕ} (h : x.Pre μ fr) (hfr : fr ≤ fr') :
    x.Pre μ fr' :=
  { h with
    belowAB := h.belowAB.trans hfr
    belowBC := h.belowBC.trans hfr
    belowAC := h.belowAC.trans hfr }

/-- Three matrices one after the other, with the free pointer behind them, are an instance. -/
theorem triPre_of_arrays {n U base : ℕ} {AB BC AC : List ℤ} {μ : ℕ → ℤ} (hn : 1 ≤ n) (hU : 1 ≤ U)
    (hAB : ArrayAt μ base AB (n * n) U (base + 3 * (n * n)))
    (hBC : ArrayAt μ (base + n * n) BC (n * n) U (base + 3 * (n * n)))
    (hAC : ArrayAt μ (base + 2 * (n * n)) AC (n * n) U (base + 3 * (n * n))) :
    (⟨n, U, base, base + n * n, base + 2 * (n * n), AB, BC, AC⟩ : TriInst).Pre μ
      (base + 3 * (n * n)) :=
  ⟨hn, hU, hAB.len, hBC.len, hAC.len, hAB.seg, hBC.seg, hAC.seg, hAB.bound, hBC.bound, hAC.bound,
    hAB.below, hBC.below, hAC.below⟩

/-- **Exact Triangle**: et(n, U, ab, bc, ac, fr) returns 1 if there is a zero triangle and 0 if not.
-/
noncomputable def etTask : Task where
  Inst := TriInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac]
  Pre := TriInst.Pre
  Post x μ fr r μ' := r = flag (triOf x.n x.AB x.BC x.AC).HasZeroTriangle ∧ Kept μ μ' fr

/-- **Negative Triangle**: nt(n, U, ab, bc, ac, fr) returns 1 if there is a negative triangle and 0
if not. -/
noncomputable def ntTask : Task where
  Inst := TriInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.ab, x.bc, x.ac]
  Pre := TriInst.Pre
  Post x μ fr r μ' := r = flag (triOf x.n x.AB x.BC x.AC).HasNegativeTriangle ∧ Kept μ μ' fr

/-- A list of `N` numbers in the memory. -/
structure VecInst : Type where
  N : ℕ
  U : ℕ
  a : ℕ
  X : List ℤ

/-- The list lies below the free pointer, and its entries are bounded by `U`. -/
structure VecInst.Pre (x : VecInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  N_pos : 1 ≤ x.N
  U_pos : 1 ≤ x.U
  len : x.X.length = x.N
  seg : Seg μ x.a x.X
  le : AbsLe x.X x.U
  below : x.a + x.N ≤ fr

/-- **Convolution-3SUM**: c3(N, U, x, fr) returns 1 if `x_i + x_j = x_{i+j}` for some `i`, `j`, and
0 if not. -/
noncomputable def c3Task : Task where
  Inst := VecInst
  size x := x.N
  bound x := x.U
  args x := [x.N, x.U, x.a]
  Pre := VecInst.Pre
  Post x μ fr r μ' := r = flag (Convolution3SUM (vecOf x.N x.X)) ∧ Kept μ μ' fr

/-- **3SUM**: s3(n, U, x, fr) returns 1 if three of the numbers, at different positions, sum to 0,
and 0 if not. -/
noncomputable def s3Task : Task where
  Inst := VecInst
  size x := x.N
  bound x := x.U
  args x := [x.N, x.U, x.a]
  Pre := VecInst.Pre
  Post x μ fr r μ' := r = flag (ThreeSum (vecOf x.N x.X)) ∧ Kept μ μ' fr

/-- Two `n × n` matrices in the memory, and the place for a third. -/
structure MatInst : Type where
  n : ℕ
  U : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  A : List ℤ
  B : List ℤ

/-- The two matrices and the place for the product lie below the free pointer; the place for the
product does not meet the two matrices. -/
structure MatInst.Pre (x : MatInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  U_pos : 1 ≤ x.U
  lenA : x.A.length = x.n * x.n
  lenB : x.B.length = x.n * x.n
  segA : Seg μ x.a x.A
  segB : Seg μ x.b x.B
  leA : AbsLe x.A x.U
  leB : AbsLe x.B x.U
  belowA : x.a + x.n * x.n ≤ fr
  belowB : x.b + x.n * x.n ≤ fr
  belowC : x.c + x.n * x.n ≤ fr
  apartA : Apart x.a (x.n * x.n) x.c (x.n * x.n)
  apartB : Apart x.b (x.n * x.n) x.c (x.n * x.n)

/-- **The (min,+)-product**: mp(n, U, a, b, c, fr) writes the product of the matrices at `a` and `b`
to `c`. -/
def mpTask : Task where
  Inst := MatInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.a, x.b, x.c]
  Pre := MatInst.Pre
  Post x μ fr _ μ' := Seg μ' x.c (minPlusList x.n x.A x.B) ∧ KeptBut μ μ' fr x.c (x.n * x.n)

/-- A directed graph in the memory: adjacency matrix and weights, and the place for the `2n²` cells
of the answer. -/
structure GraphInst : Type where
  n : ℕ
  U : ℕ
  adj : ℕ
  w : ℕ
  out : ℕ
  ADJ : List ℤ
  W : List ℤ

/-- The graph and the place for the answer lie below the free pointer; the graph has no negative
cycle. -/
structure GraphInst.Pre (x : GraphInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  U_pos : 1 ≤ x.U
  lenADJ : x.ADJ.length = x.n * x.n
  lenW : x.W.length = x.n * x.n
  segADJ : Seg μ x.adj x.ADJ
  segW : Seg μ x.w x.W
  zeroOne : ∀ e ∈ x.ADJ, e = 0 ∨ e = 1
  leW : AbsLe x.W x.U
  belowADJ : x.adj + x.n * x.n ≤ fr
  belowW : x.w + x.n * x.n ≤ fr
  belowOut : x.out + 2 * (x.n * x.n) ≤ fr
  apartADJ : Apart x.adj (x.n * x.n) x.out (2 * (x.n * x.n))
  apartW : Apart x.w (x.n * x.n) x.out (2 * (x.n * x.n))
  noNegativeCycle : NoNegativeCycle (graphOf x.n x.ADJ x.W)

/-- **APSP**: ap(n, U, adj, w, out, fr) writes two cells for each pair `(i, j)`, at
`out + 2 (i n + j)`: 1 and the distance from `i` to `j` if `j` can be reached from `i`, and 0 in the
first cell if not. -/
def apTask : Task where
  Inst := GraphInst
  size x := x.n
  bound x := x.U
  args x := [x.n, x.U, x.adj, x.w, x.out]
  Pre := GraphInst.Pre
  Post x μ fr _ μ' :=
    (∃ dist : Fin x.n → Fin x.n → WithTop ℤ, IsDistanceMatrix (graphOf x.n x.ADJ x.W) dist ∧
    ∀ i j : Fin x.n,
      (dist i j = ⊤ → μ' (x.out + 2 * (i.val * x.n + j.val)) = 0) ∧
      ∀ z : ℤ, dist i j = (z : WithTop ℤ) →
        μ' (x.out + 2 * (i.val * x.n + j.val)) = 1 ∧
          μ' (x.out + 2 * (i.val * x.n + j.val) + 1) = z) ∧
    KeptBut μ μ' fr x.out (2 * (x.n * x.n))

/-! ## The thin matrix product and the lopsided triangle problems -/

/-- Matrices `X` (`N × D`) and `Y` (`D × N`), row by row, `w` wanted positions (rows in `WI`,
columns in `WJ`), and the place for `w` answers. -/
structure ThinInst : Type where
  /-- The number of rows of `X` and of columns of `Y`. -/
  N : ℕ
  /-- The number of columns of `X` and of rows of `Y`. -/
  D : ℕ
  /-- The number of wanted positions. -/
  w : ℕ
  /-- The bound on the absolute values of the entries. -/
  U : ℕ
  /-- The address of `X`. -/
  x : ℕ
  /-- The address of `Y`. -/
  y : ℕ
  /-- The address of `WI`. -/
  wi : ℕ
  /-- The address of `WJ`. -/
  wj : ℕ
  /-- The address of the answers. -/
  out : ℕ
  /-- The first matrix, row by row. -/
  X : List ℤ
  /-- The second matrix, row by row. -/
  Y : List ℤ
  /-- The rows of the wanted positions. -/
  WI : List ℕ
  /-- The columns of the wanted positions. -/
  WJ : List ℕ

/-- Everything lies below the free pointer, the entries are bounded by `U`, the positions are
distinct positions of an `N × N` matrix, and the place for the answers meets none of the inputs. -/
structure ThinInst.Pre (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  N_pos : 1 ≤ x.N
  D_pos : 1 ≤ x.D
  U_pos : 1 ≤ x.U
  lenX : x.X.length = x.N * x.D
  lenY : x.Y.length = x.D * x.N
  lenWI : x.WI.length = x.w
  lenWJ : x.WJ.length = x.w
  segX : Seg μ x.x x.X
  segY : Seg μ x.y x.Y
  segWI : SegN μ x.wi x.WI
  segWJ : SegN μ x.wj x.WJ
  leX : AbsLe x.X x.U
  leY : AbsLe x.Y x.U
  ltWI : ∀ i ∈ x.WI, i < x.N
  ltWJ : ∀ j ∈ x.WJ, j < x.N
  nodup : (x.WI.zip x.WJ).Nodup
  belowX : x.x + x.N * x.D ≤ fr
  belowY : x.y + x.D * x.N ≤ fr
  belowWI : x.wi + x.w ≤ fr
  belowWJ : x.wj + x.w ≤ fr
  belowOut : x.out + x.w ≤ fr
  apartX : Apart x.out x.w x.x (x.N * x.D)
  apartY : Apart x.out x.w x.y (x.D * x.N)
  apartWI : Apart x.out x.w x.wi x.w
  apartWJ : Apart x.out x.w x.wj x.w

/-! The ten arguments of a procedure for one of these tasks, as local variables. -/

namespace ThinArg

/-- N. -/
abbrev Rows : ℕ := 0
/-- D. -/
abbrev Cols : ℕ := 1
/-- The number w of wanted positions. -/
abbrev Wanted : ℕ := 2
/-- The bound U on the entries. -/
abbrev Bound : ℕ := 3
/-- The address of X. -/
abbrev AdrX : ℕ := 4
/-- The address of Y. -/
abbrev AdrY : ℕ := 5
/-- The address of the rows of the wanted positions. -/
abbrev AdrWI : ℕ := 6
/-- The address of their columns. -/
abbrev AdrWJ : ℕ := 7
/-- The address of the output. -/
abbrev AdrOut : ℕ := 8
/-- The free pointer. -/
abbrev Free : ℕ := 9

end ThinArg

/-- The entries of both matrices are 0 or 1. -/
def ThinInst.ZeroOne (x : ThinInst) : Prop := (∀ v ∈ x.X, v = 0 ∨ v = 1) ∧ ∀ v ∈ x.Y, v = 0 ∨ v = 1

/-- The entry `(XY)[I, J]`. -/
def thinEntry (N D : ℕ) (X Y : List ℤ) (I J : ℕ) : ℤ :=
  ((List.range D).map fun k => X.getD (I * D + k) 0 * Y.getD (k * N + J) 0).sum

/-- The wanted entries, in the order of the positions. -/
def thinOut (N D : ℕ) (X Y : List ℤ) (WI WJ : List ℕ) : List ℤ :=
  (WI.zip WJ).map fun q => thinEntry N D X Y q.1 q.2

/-- **The wanted entries of a thin matrix product** (Theorem 5, Corollary 26):
`thin(N, D, w, U, x, y, wi, wj, out, fr)`. -/
def thinTask : TaskN where
  Inst := ThinInst
  pars x := [x.N, x.D, x.w, x.U]
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre := ThinInst.Pre
  Post x μ fr _ μ' := Seg μ' x.out (thinOut x.N x.D x.X x.Y x.WI x.WJ) ∧ KeptBut μ μ' fr x.out x.w

/-- **#Lop-AE-SparseTri** (Definition 14), the graph given by its two biadjacency matrices: the same
call with `U = 1` on matrices of zeros and ones; the answers are the numbers of common
neighbours. -/
def lopCountTask : TaskN where
  Inst := ThinInst
  pars x := [x.N, x.D, x.w]
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre x μ fr := x.Pre μ fr ∧ x.ZeroOne ∧ x.U = 1
  Post x μ fr _ μ' := Seg μ' x.out (thinOut x.N x.D x.X x.Y x.WI x.WJ) ∧ KeptBut μ μ' fr x.out x.w

/-- **Lop-AE-SparseTri** (Definition 13): the answer is 1 if the pair has a common neighbour and 0
if not. -/
def lopDetectTask : TaskN where
  Inst := ThinInst
  pars x := [x.N, x.D, x.w]
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre x μ fr := x.Pre μ fr ∧ x.ZeroOne ∧ x.U = 1
  Post x μ fr _ μ' :=
    Seg μ' x.out ((thinOut x.N x.D x.X x.Y x.WI x.WJ).map fun v => if v = 0 then 0 else 1) ∧
      KeptBut μ μ' fr x.out x.w

/-- "The thin matrix product is solved in time `T N D w' u`", where `w'` is an upper bound on the
number `w` of wanted positions and `u` one on the bound `U`. -/
def ThinSolvedIn (T : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ (P : Program) (p : ℕ) (Tn : List ℕ → ℕ) (need : List ℕ → Need), PolyNeedN need ∧
    SolvesN thinTask P p Tn need ∧
    ∀ (N D w w' U : ℕ) (u : ℝ), 1 ≤ N → 1 ≤ D → 1 ≤ U → w ≤ w' → (U : ℝ) ≤ u →
      (Tn [N, D, w, U] : ℝ) ≤ T N D w' u

/-- "The task (one of the two lopsided triangle problems) is solved in time `T n D w'`", where `w'`
is an upper bound on the number `w` of query pairs. -/
def LopSolvedIn (task : TaskN) (T : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ (P : Program) (p : ℕ) (Tn : List ℕ → ℕ) (need : List ℕ → Need), PolyNeedN need ∧
    SolvesN task P p Tn need ∧
    ∀ (n D w w' : ℕ), 1 ≤ n → 1 ≤ D → w ≤ w' → (Tn [n, D, w] : ℝ) ≤ T n D w'

end Light
end

section
/-! unit: Submission.ThreeSum.OriginalThreeSum (from Submission/Submission/ThreeSum/OriginalThreeSum.lean) -/

/-! # Exact original-position semantics at the benchmark task boundary -/

namespace ThreeSum.OriginalThreeSum

open Light ThreeSumApsp.Spec

theorem distinct_iff_end {n : ℕ} (x : Fin n → ℤ) :
    Coloring.DistinctZeroSum x ↔ EndStatement.ThreeSum.yes x := by
  constructor
  · rintro ⟨i,j,k,hij,hik,hjk,hzero⟩
    exact ⟨i,j,k,hij,hjk,hik,hzero⟩
  · rintro ⟨i,j,k,hij,hjk,hik,hzero⟩
    exact ⟨i,j,k,hij,hik,hjk,hzero⟩

theorem flag_of_decision {n : ℕ} (x : Fin n → ℤ) {r : ℤ}
    (hbool : r=0 ∨ r=1) (hcorrect : r=1 ↔ Coloring.DistinctZeroSum x) :
    r=ThreeSumApsp.flag (ThreeSumApsp.ThreeSum x) := by
  by_cases hx : Coloring.DistinctZeroSum x
  · rw [ThreeSumApsp.flag_of ((distinct_iff_end x).mp hx)]
    exact hcorrect.mpr hx
  · rw [ThreeSumApsp.flag_of_not (fun h => hx ((distinct_iff_end x).mpr h))]
    rcases hbool with h | h
    · exact h
    · exact False.elim (hx (hcorrect.mp h))

theorem task_read {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ} (H : x.Pre μ fr) :
    ∀ i : Fin x.N, μ (x.a+i.val)=vecOf x.N x.X i := by
  intro i
  exact H.seg.getD (by rw [H.len]; exact i.isLt) 0

theorem task_bound {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ} (H : x.Pre μ fr) :
    ∀ i : Fin x.N, |vecOf x.N x.X i| ≤ (x.U : ℤ) := by
  intro i
  exact ThreeSumApsp.AbsLe.abs_getD_le (Int.natCast_nonneg _) H.le i.val

theorem task_post {x : VecInst} {μ ν : ℕ → ℤ} {fr : ℕ} {r : ℤ}
    (hbool : r=0 ∨ r=1) (hcorrect : r=1 ↔ Coloring.DistinctZeroSum (vecOf x.N x.X))
    (hkeep : Kept μ ν fr) : s3Task.Post x μ fr r ν :=
  ⟨flag_of_decision _ hbool hcorrect,hkeep⟩

end ThreeSum.OriginalThreeSum
end

section
/-! unit: Submission.ThreeSum.LightBruteThreeSum (from Submission/Submission/ThreeSum/LightBruteThreeSum.lean) -/

/-!
# A complete original-input solver for the finite exceptional sizes

This four-procedure program checks every original-position triple and all
three inequalities between its indices. Its time is polynomial but is not
the target subquadratic bound. It supplies the exact fallback needed before
the asymptotic parameter regime, with no hypothesis on the integer values
beyond the task's given magnitude bound.
-/

namespace ThreeSum.LightBruteThreeSum

open Light ThreeSumApsp.Spec

set_option maxRecDepth 10000

def body (pScan : ℕ) : Stmt :=
  (Stmt.seq (
  .set 4 ((Expr.op Op.mul (Expr.op Op.mul (v 0 ) ( v 0 )) ( v 0))) ) (
  .call pScan [v 2,v 0,v 4] 0
))

def time (n : ℕ) : ℕ := LightOriginalTripleScan.time n (n^3)+100

def need (n U : ℕ) : Need :=
  ⟨LightOriginalTripleRow.word n U,0,n^3+3⟩

def program : Program := LightOriginalTripleScan.program ++ [body 2]

theorem program_length : program.length=4 := rfl

variable {lim : Limits} {P : Program}

theorem meets {pMain pScan pRow pDivide src n U fr d : ℕ} (x : Fin n → ℤ) (μ : ℕ → ℤ)
    (hp : P[pMain]?=some (body pScan))
    (hscan : P[pScan]?=some (LightOriginalTripleScan.body pScan pRow))
    (hrow : P[pRow]?=some (LightOriginalTripleRow.body pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (hn : 0 < n) (hsrc : src+n ≤ fr) (H : (need n U).Ok lim fr d)
    (hread : ∀ i : Fin n, μ (src+i.val)=x i) (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim P pMain d [n,U,src,fr] μ (time n)
      (fun r ν => (r=0 ∨ r=1) ∧ (r=1 ↔ Coloring.DistinctZeroSum x) ∧ ν=μ) := by
  have hw := H.word
  have hs := H.space
  have hspace : src+n ≤ lim.space := hsrc.trans (by have := H.cells; simp only [need,add_zero] at this; exact this)
  have hd : d+n^3+3 ≤ lim.depth := H.depth
  have hn3 : (n^3 : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp [need,LightOriginalTripleRow.word]; omega)).trans hw
  have hn2 : n*n ≤ n^3 := by
    have hh := Nat.le_mul_of_pos_right (n*n) hn
    simpa only [pow_succ,pow_zero,one_mul] using hh
  have h2Word : (n : ℤ)*(n : ℤ) ≤ lim.word :=
    (by exact_mod_cast hn2 : (n : ℤ)*(n : ℤ) ≤ (n^3 : ℤ)).trans hn3
  have h3Eq : (n : ℤ)*(n : ℤ)*(n : ℤ)=(n^3 : ℕ) := by push_cast; ring
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (n^3 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3Eq, LightOriginalTripleScan.time, LightOriginalTripleRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [h3Eq, LightOriginalTripleScan.time, LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, h3Eq, LightOriginalTripleScan.time, LightOriginalTripleRow.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hc := LightOriginalTripleScan.meets (d := d+1) x μ hscan hrow hdivide hn le_rfl
    hs hspace H.word (by omega) hread hbound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightOriginalTripleScan.time, LightOriginalTripleRow.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightOriginalTripleScan.time, LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightOriginalTripleScan.time, LightOriginalTripleRow.time] <;> omega)
      on_goal -1 => (rintro r ν ⟨hbool,hcorrect,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  exact ⟨hbool,hcorrect.trans (BruteTripleIndex.hit_complete x hn),hmem⟩

theorem poly_need : PolyNeed need := by
  refine ⟨5,3,fun n U => ?_⟩
  let B : ℕ := ((n+1)*(U+1))^3
  have hbaseN : n+1 ≤ (n+1)*(U+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hbaseU : U+1 ≤ (n+1)*(U+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hbase : 1 ≤ (n+1)*(U+1) := Nat.mul_le_mul (by omega : 1 ≤ n+1) (by omega : 1 ≤ U+1)
  have hcube : (n+1)*(U+1) ≤ B := by
    have hh := Nat.le_mul_of_pos_left ((n+1)*(U+1))
      (Nat.one_le_pow 2 _ hbase)
    simpa only [B,pow_succ,pow_zero,one_mul] using hh
  have hN : n ≤ B := (by omega : n ≤ n+1).trans (hbaseN.trans hcube)
  have hU : U ≤ B := (by omega : U ≤ U+1).trans (hbaseU.trans hcube)
  have hN3 : n^3 ≤ B := Nat.pow_le_pow_left (by omega : n ≤ (n+1)*(U+1)) 3
  have h1 : 1 ≤ B := Nat.one_le_pow _ _ hbase
  have hp : polyBound 5 3 [n,U]=32*B := by simp [polyBound,B]
  rw [hp]
  simp only [need,LightOriginalTripleRow.word]
  omega

theorem solves : Solves s3Task program 3 (fun n _ => time n) need := by
  refine ⟨body 2,rfl,fun R lim d x μ fr H hok => ?_⟩
  have hp : (program++R)[3]?=some (body 2) := getElem?_append_of_eq_some (by rfl) R
  have hs : (program++R)[2]?=some (LightOriginalTripleScan.body 2 0) := getElem?_append_of_eq_some (by rfl) R
  have hr : (program++R)[0]?=some (LightOriginalTripleRow.body 1) := getElem?_append_of_eq_some (by rfl) R
  have hv : (program++R)[1]?=some LightSmallDivide.body := getElem?_append_of_eq_some (by rfl) R
  have hh := meets (P := program++R) (pMain := 3) (d := d) (vecOf x.N x.X) μ hp hs hr hv
    H.N_pos H.below hok (OriginalThreeSum.task_read H) (OriginalThreeSum.task_bound H)
  obtain ⟨b,hb,he⟩ := hh.mono le_rfl (fun r ν ⟨hbool,hcorrect,hmem⟩ =>
    OriginalThreeSum.task_post (x := x) (μ := μ) (ν := ν) (fr := fr)
      hbool hcorrect (by subst ν; exact SameOn.refl))
  have heq : b=body 2 := Option.some.inj (hb.symm.trans hp)
  subst b
  exact he

end ThreeSum.LightBruteThreeSum
end

section
/-! unit: Submission.ThreeSum.LightCoefficientDecode (from Submission/Submission/ThreeSum/LightCoefficientDecode.lean) -/

/-!
# Actual little-endian coefficient decoding

The power table is ordinary memory. Each output coefficient is computed by
the checked radix-digit procedure; the caller supplies the table's exact
contents and this procedure preserves every cell outside its output row.
-/

namespace ThreeSum.LightCoefficientDecode

open Light


def digit (p code coordinate : ℕ) : ℕ := code/p^coordinate%p

def body (pDigit : ℕ) : Stmt :=
  .for 8 (v 7) (
    (Stmt.seq (
    .call pDigit [v 2,M ((Expr.op Op.add (v 3 ) ( ((Expr.op Op.add (v 4 ) ( (Expr.op Op.mul (v 5 ) ( v 8)))))))),v 1] 9 ) (
    .store ((Expr.op Op.add (v 6 ) ( v 8))) (v 9))))

def time (n k : ℕ) : ℕ := n*(LightRadixDigit.time k+100)+6
def word (W p k start stride : ℕ) : ℕ :=
  4*(k+p^(W+1)+p+W+start+stride+2)

def Inv (μ : ℕ → ℤ) (W p k powers start stride dst n i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,p,k,powers,start,stride,dst,n,i,r],μ'⟩ ∧
    (∀ j < i, μ' (dst+j) = (digit p k (start+stride*j) : ℤ)) ∧
    SameOutside μ μ' dst n

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pDigit pDivide : ℕ}
    (hmain : P[pMain]? = some (body pDigit))
    (hdigit : P[pDigit]? = some (LightRadixDigit.body pDivide))
    (hdivide : P[pDivide]? = some LightSmallDivide.body)
    {μ : ℕ → ℤ} {W p k powers start stride dst n : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hp : 1 ≤ p)
    (hspace : dst+n ≤ lim.space) (hpowers : powers+(W+1) ≤ lim.space)
    (hsep : Apart powers (W+1) dst n)
    (hword : (word W p k start stride : ℤ) ≤ lim.word)
    (hcoords : ∀ i < n, start+stride*i < W)
    (hread : ∀ e ≤ W, μ (powers+e) = ((p^e : ℕ) : ℤ)) :
    Meets lim P pMain d [W,p,k,powers,start,stride,dst,n] μ (time n k)
      (fun _ μ' =>
        (∀ i < n, μ' (dst+i) = (digit p k (start+stride*i) : ℤ)) ∧
        SameOutside μ μ' dst n) := by
  have hbudget (x : ℕ) (hx : x ≤ word W p k start stride) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hkWord := hbudget k (by unfold word; omega)
  have hpWord := hbudget p (by unfold word; omega)
  have hstrideWord := hbudget stride (by unfold word; omega)
  have hstartWord := hbudget start (by unfold word; omega)
  have hWWord := hbudget W (by unfold word; omega)
  have h1Word := hbudget 1 (by unfold word; omega)
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ W p k powers start stride dst n) n
    (LightRadixDigit.time k+92) ?_ ?_ ?_ ?_
  · refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro i hi; omega
  · rintro i _ hi _ ⟨r,μ',rfl,written,kept⟩
    have hc := hcoords i hi
    let e := start+stride*i
    have he : e ≤ W := by unfold e; omega
    have hpbound : p^e ≤ p^(W+1) := Nat.pow_le_pow_right hp (by omega)
    have hpWord' := hbudget (p^e) (by unfold word; omega)
    have hmulWord : (stride : ℤ)*i ≤ lim.word := by
      have hh : stride*i ≤ W := by omega
      exact (by exact_mod_cast hh : (stride : ℤ)*i ≤ (W : ℤ)).trans hWWord
    have hmulNonneg : (0 : ℤ) ≤ (stride : ℤ)*i := by positivity
    have hcZ : (start : ℤ)+(stride : ℤ)*i < W := by exact_mod_cast hc
    have haddr : ((powers : ℤ)+((start : ℤ)+(stride : ℤ)*i)).toNat = powers+e := by
      unfold e
      norm_cast
    have hpower : μ' (powers+e) = ((p^e : ℕ) : ℤ) := by
      rw [kept _ (by omega)]
      exact hread e he
    have hcallWord : (LightRadixDigit.word k (p^e) p : ℤ) ≤ lim.word := by
      apply hbudget
      unfold LightRadixDigit.word word
      omega
    have hcall := LightRadixDigit.meets (d := d+1) (k := k) (b := p^e) (p := p)
      hdigit hdivide μ' (by omega) hcallWord
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddr, hpower, e, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [haddr, hpower, e, LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, haddr, hpower, e, LightRadixDigit.time] <;> omega)
      on_goal -1 => (rintro value μ₁ ⟨hvalue,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₁
    have hv : value = (digit p k (start+stride*i) : ℤ) := hvalue
    have hvBound : digit p k (start+stride*i) ≤ k :=
      (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
    have hvWord : (digit p k (start+stride*i) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr hvBound).trans hkWord
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) (digit p k (start+stride*i) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hv, LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hv, LightRadixDigit.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,value,
      Function.update μ' (dst+i) (digit p k (start+stride*i) : ℤ),
      by simp [update_frame_setLocal],?_,kept.update ⟨by omega,by omega⟩ _⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Function.update_of_ne (by omega)]
      exact written j hj
    · simp
  · rintro _ _ ⟨r,μ',rfl,written,kept⟩
    exact ⟨written,kept⟩
  · rintro i _ _ _ ⟨r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body 1,LightRadixDigit.body 2,LightSmallDivide.body]

theorem program_meets
    {μ : ℕ → ℤ} {W p k powers start stride dst n : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hp : 1 ≤ p)
    (hspace : dst+n ≤ lim.space) (hpowers : powers+(W+1) ≤ lim.space)
    (hsep : Apart powers (W+1) dst n)
    (hword : (word W p k start stride : ℤ) ≤ lim.word)
    (hcoords : ∀ i < n, start+stride*i < W)
    (hread : ∀ e ≤ W, μ (powers+e) = ((p^e : ℕ) : ℤ)) :
    Meets lim program 0 d [W,p,k,powers,start,stride,dst,n] μ (time n k)
      (fun _ μ' =>
        (∀ i < n, μ' (dst+i) = (digit p k (start+stride*i) : ℤ)) ∧
        SameOutside μ μ' dst n) :=
  meets rfl rfl rfl hw hd hp hspace hpowers hsep hword hcoords hread

end ThreeSum.LightCoefficientDecode
end

section
/-! unit: Submission.ThreeSum.LightColorScan (from Submission/Submission/ThreeSum/LightColorScan.lean) -/

/-!
# Execute the finite coloring search

The recursive driver reuses one six-cell parameter row and all subsequent
per-color scratch. Once a color accepts, later color calls are skipped.
This is a compositional execution theorem: the concrete selected-color
decision procedure must supply the explicit per-color call contract below.
It does not assert existence of that still-being-integrated solver.
-/

namespace ThreeSum.LightColorScan

open Light ColorParameters ColorScan

set_option maxRecDepth 10000

/-- Source, length, persistent parameter header, reusable row, width, prefix length. -/
def body (pSelf pParameters pColor : ℕ) : Stmt :=
  .ite ((Cond.lt (k 0 ) ( v 5)))
    ((Stmt.seq (.call pSelf [v 0,v 1,v 2,v 3,v 4,(Expr.op Op.sub (v 5 ) ( k 1))] 6 ) (
      .ite ((Cond.lt (k 0 ) ( v 6)))
        (.set 0 (k 1))
        ((Stmt.seq (.set 7 ((Expr.op Op.sub (v 5 ) ( k 1))) ) (Stmt.seq (
          .call pParameters [v 4,v 7,v 3] 8 ) (Stmt.seq (
          .call pColor [v 0,v 1,v 2,v 3,(Expr.op Op.add (v 3 ) ( k 6))] 9 ) (
          .set 0 (v 9)))))))))
    (.set 0 (k 0))

def time (colorTime W t : ℕ) : ℕ :=
  t*(100*count W+colorTime+3000)+100

structure Procs (P : Program) (pMain : ℕ) where
  pParameters : ℕ
  pDivide : ℕ
  pColor : ℕ
  main : P[pMain]?=some (body pMain pParameters pColor)
  parameters : P[pParameters]?=some (LightColorParameters.body pDivide)
  divide : P[pDivide]?=some LightSmallDivide.body

variable {lim : Limits} {P : Program}

theorem Procs.meets {pMain src n params free W colorTime colorDepth : ℕ}
    (R : Procs P pMain) (x : Fin n → ℤ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : free+6 ≤ lim.space) (hsrc : src ≤ free) (hparams : params ≤ free)
    (hword : ((n+count W+W+100 : ℕ) : ℤ) ≤ lim.word)
    (hcolor : ∀ (i : ℕ) (hi : i < count W) (ν : ℕ → ℤ),
      Kept μ ν free → Seg ν free (fields (parameter hi)) →
      ∀ dd : ℕ, dd+colorDepth ≤ lim.depth →
      Meets lim P R.pColor dd [src,n,params,free,free+6] ν colorTime
        (fun r ξ => (r=0 ∨ r=1) ∧
          (r=1 ↔ ColorClassLists.witness (parameter hi) x) ∧ Kept ν ξ free))
    {t d : ℕ} {ν : ℕ → ℤ} (ht : t ≤ count W)
    (hd : d+t+colorDepth+3 ≤ lim.depth) (hkeep : Kept μ ν free) :
    Meets lim P pMain d [src,n,params,free,W,t] ν (time colorTime W t)
      (fun r ξ => (r=0 ∨ r=1) ∧ (r=1 ↔ Hit x W t) ∧ Kept ν ξ free) := by
  have hsmall (a : ℕ) (ha : a ≤ n+count W+W+100) : (a : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ha).trans hword
  have htwo := hsmall 2 (by omega)
  have hW := hsmall W (by omega)
  have hcount := hsmall (count W) (by omega)
  have hn := hsmall n (by omega)
  induction t generalizing d ν with
  | zero =>
      apply Meets.of_body R.main
      unfold body time
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ)<0) (fun hbad => ?_) (fun hno => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      · omega
      · (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp,by simp [hit_zero],SameOn.refl⟩
  | succ t ih =>
      have ht' : t < count W := by omega
      apply Meets.of_body R.main
      unfold body time
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ)<((t+1 : ℕ) : ℤ)) (fun hyes => ?_) (fun hbad => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      · have hrec := ih (d := d+1) (ν := ν) (by omega) (by omega) hkeep
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrec _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrec ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      on_goal -1 => (rintro prev ν₁ ⟨hprevBool,hprev,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
        have hprevRange : 0 ≤ prev ∧ prev ≤ 1 := by rcases hprevBool with hh | hh <;> omega
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ)< prev) (fun hhit => ?_) (fun hmiss => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
        · have hh := hit_mono (by omega : t ≤ t+1) (hprev.mp (by omega))
          (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
          exact ⟨by simp,by simpa using hh,hkeep₁⟩
        · have hnoHit : ¬ Hit x W t := fun hh => hmiss (by have := hprev.mpr hh; omega)
          (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (t : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
          have hp := LightColorParameters.meets (d := d+1) (W := W) (t := t) (free := free)
            (μ := ν₁) R.parameters R.divide hw hspace (hsmall _ (by omega)) (by omega)
          (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, LightColorParameters.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, LightColorParameters.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, LightColorParameters.time] <;> omega)
      on_goal -1 => (rintro row ν₂ ⟨hrow,hdata,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
          have hrowData : Seg ν₂ free (fields (parameter ht')) := by
            simpa only [fields_parameter] using hdata
          have hkeepBefore : Kept ν₁ ν₂ free := fun i hi => hkeep₂ i (Or.inl hi)
          have htotal : Kept μ ν₂ free := fun i hi =>
            (hkeepBefore i hi).trans ((hkeep₁ i hi).trans (hkeep i hi))
          have hc := hcolor t ht' ν₂ htotal hrowData (d+1) (by omega)
          (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, LightColorParameters.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, LightColorParameters.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, LightColorParameters.time] <;> omega)
      on_goal -1 => (rintro result ξ ⟨hbool,hresult,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
          have hrange : 0 ≤ result ∧ result ≤ 1 := by rcases hbool with hh | hh <;> omega
          (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen result ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, LightColorParameters.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, LightColorParameters.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, LightColorParameters.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
          refine ⟨hbool,?_,?_⟩
          · rw [hit_succ x ht',or_iff_right hnoHit]
            exact hresult
          · intro i hi
            exact (hkeep₃ i hi).trans ((hkeepBefore i hi).trans (hkeep₁ i hi))
      · omega

end ThreeSum.LightColorScan
end

section
/-! unit: Submission.ThreeSum.LightColorScanHost (from Submission/Submission/ThreeSum/LightColorScanHost.lean) -/

/-! # Load the actual index width and run the entire coloring family -/

namespace ThreeSum.LightColorScanHost

open Light ColorParameters LightColorParametersCosts

set_option maxRecDepth 10000

def body (pScan : ℕ) : Stmt :=
  (Stmt.seq (
  .set 4 ((Expr.op Op.add (M (v 2) ) ( k 1))) ) (Stmt.seq (
  .set 5 ((Expr.op Op.mul (Expr.op Op.mul (k 81 ) ( v 4 )) ( v 4))) ) (
  .call pScan [v 0,v 1,v 2,v 3,v 4,v 5] 0
)))

def time (colorTime n : ℕ) : ℕ :=
  LightColorScan.time colorTime (width n) (count (width n))+100

def word (n : ℕ) : ℕ := n+count (width n)+width n+100

theorem parameters_bits {n params : ℕ} {μ : ℕ → ℤ}
    (H : Seg μ params (LightParameterInit.values n)) : μ params=(Scales.inputBits n : ℤ) := by
  have hh := H 0 (by simp [LightParameterInit.values,LightScales.values])
  simpa [LightParameterInit.values,LightScales.values] using hh

structure Procs (P : Program) (pMain : ℕ) where
  pScan : ℕ
  scan : LightColorScan.Procs P pScan
  main : P[pMain]?=some (body pScan)

variable {lim : Limits} {P : Program}

theorem Procs.meets {pMain src n params free colorTime colorDepth d : ℕ}
    (R : Procs P pMain) (x : Fin n → ℤ) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : free+6 ≤ lim.space) (hsrc : src ≤ free) (hparams : params < free)
    (hword : (word n : ℤ) ≤ lim.word)
    (hd : d+count (width n)+colorDepth+4 ≤ lim.depth)
    (hread : μ params=(Scales.inputBits n : ℤ))
    (hcolor : ∀ (i : ℕ) (hi : i < count (width n)) (ν : ℕ → ℤ),
      Kept μ ν free → Seg ν free (fields (parameter hi)) →
      ∀ dd : ℕ, dd+colorDepth ≤ lim.depth →
      Meets lim P R.scan.pColor dd [src,n,params,free,free+6] ν colorTime
        (fun r ξ => (r=0 ∨ r=1) ∧
          (r=1 ↔ ColorClassLists.witness (parameter hi) x) ∧ Kept ν ξ free)) :
    Meets lim P pMain d [src,n,params,free] μ (time colorTime n)
      (fun r ξ => (r=0 ∨ r=1) ∧
        (r=1 ↔ Coloring.DistinctZeroSum x) ∧ Kept μ ξ free) := by
  have hWpos : 0 < width n := by unfold width; omega
  have hprod : 81*width n ≤ count (width n) := by
    unfold count
    have hh := Nat.le_mul_of_pos_right (width n) hWpos
    nlinarith
  have hcount : (count (width n) : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (by unfold word; omega)).trans hword
  have hprodWord : (81 : ℤ)*(width n : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast hprod : (81 : ℤ)*(width n : ℤ) ≤ (count (width n) : ℤ)).trans hcount
  have hfull : (81 : ℤ)*(width n : ℤ)*(width n : ℤ)=(count (width n) : ℤ) := by
    simp only [count,pow_two,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hbits : (Scales.inputBits n : ℤ)+1=(width n : ℤ) := by simp [width]
  apply Meets.of_body R.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (width n : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread, hbits, word, LightColorScan.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hread, hbits, word, LightColorScan.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread, hbits, word, LightColorScan.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count (width n) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfull, hprodWord, word, LightColorScan.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hfull, hprodWord, word, LightColorScan.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hfull, hprodWord, word, LightColorScan.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hs := R.scan.meets x μ hw hspace hsrc hparams.le hword hcolor
    (d := d+1) (t := count (width n)) (ν := μ) le_rfl (by omega) SameOn.refl
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColorScan.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColorScan.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColorScan.time] <;> omega)
      on_goal -1 => (rintro result ξ ⟨hbool,hresult,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
  exact ⟨hbool,hresult.trans (ColorScan.hit_complete x (width_sufficient n)),hkeep⟩

end ThreeSum.LightColorScanHost
end

section
/-! unit: Submission.ThreeSum.LightColoredTwoSum (from Submission/Submission/ThreeSum/LightColoredTwoSum.lean) -/

/-! Actual scan plus logarithmic exact membership lookup for colored two-sum. -/
noncomputable section
namespace ThreeSum.LightColoredTwoSum
open Light ThreeSum.LightSubsetAddress
attribute [local instance] Classical.propDecidable

set_option maxRecDepth 12000

theorem lookup_positive_iff (target : ℕ → ℤ) (m : ℕ) (x : ℤ)
    (hs : ∀ i j, i< j → j< m → target i< target j) :
    0< LightBandLookup.result target target m x ↔ ∃ j < m, target j=x := by
  have hle : ∀ i j, i≤ j → j< m → target i≤ target j := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · exact (hs i j hlt hj).le
  constructor
  · intro hp
    cases he : BinarySearch.locate target target m x with
    | none => simp [LightBandLookup.result,he] at hp
    | some j =>
      have hh := BinarySearch.locate_sound target target m x hle he
      exact ⟨j,hh.1,le_antisymm hh.2.1 hh.2.2⟩
  · rintro ⟨j,hj,he⟩
    have hh := BinarySearch.locate_complete target target m x hle hs hj (by omega) (by omega)
    simp [LightBandLookup.result,hh]

def Hit (scan target : ℕ → ℤ) (m j : ℕ) (bad sign : ℤ) : Prop :=
  ∃ i < j, ∃ k < m, target k=sign*scan i+bad

def flag (scan target : ℕ → ℤ) (m j : ℕ) (bad sign : ℤ) : ℕ :=
  if Hit scan target m j bad sign then 1 else 0

@[simp] theorem flag_zero (scan target : ℕ → ℤ) (m : ℕ) (bad sign : ℤ) :
    flag scan target m 0 bad sign=0 := by simp [flag,Hit]

theorem flag_le_one (scan target : ℕ → ℤ) (m j : ℕ) (bad sign : ℤ) :
    flag scan target m j bad sign≤1 := by unfold flag; split <;> omega

theorem hit_succ (scan target : ℕ → ℤ) (m j : ℕ) (bad sign : ℤ) :
    Hit scan target m (j+1) bad sign ↔ Hit scan target m j bad sign ∨ ∃ k < m, target k=sign*scan j+bad := by
  unfold Hit
  constructor
  · rintro ⟨i,hi,k,hk,he⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inl ⟨i,hi,k,hk,he⟩
    · exact Or.inr ⟨k,hk,he⟩
  · rintro (⟨i,hi,k,hk,he⟩ | ⟨k,hk,he⟩)
    · exact ⟨i,by omega,k,hk,he⟩
    · exact ⟨j,by omega,k,hk,he⟩

def roundBody (pLookup : ℕ) : Stmt :=
  (Stmt.seq (
  .set 10 ((Expr.op Op.add ((Expr.op Op.mul (v 7 ) ( M ((Expr.op Op.add (v 0 ) ( v 9))))) ) ( v 6))) ) (Stmt.seq (
  .call pLookup [v 2,v 2,v 3,v 10,v 4,v 5] 11 ) (
  .ite ((Cond.lt (k 0 ) ( v 11))) (.set 8 (k 1)) .skip
)))

def body (pLookup : ℕ) : Stmt := Stmt.seq (.set 8 (k 0)) (Stmt.seq (.for 9 (v 1) (roundBody pLookup)) (.set 0 (v 8)))
def time (n L : ℕ) : ℕ := n*(LightBandLookup.time L+200)+100

def Inv (μ : ℕ → ℤ) (a n b m powers L : ℕ) (bad sign : ℤ) (scan target : ℕ → ℤ)
    (j : ℕ) (σ : State) : Prop := ∃ q r : ℤ,
    σ=⟨frame [a,n,b,m,powers,L,bad,sign,flag scan target m j bad sign,j,q,r],μ⟩

variable {lim : Limits} {P : Program}

theorem meets {pMain pLookup pSearch a n b m powers W L U d : ℕ} (bad sign : ℤ)
    (hmain : P[pMain]?=some (body pLookup))
    (hlookup : P[pLookup]?=some (LightBandLookup.body pSearch))
    (hsearch : P[pSearch]?=some (LightBandLookup.searchBody pSearch))
    (μ : ℕ → ℤ) (scan target : ℕ → ℤ)
    (hw : (lim.space : ℤ)≤ lim.word) (ha : a+n≤ lim.space) (hb : b+m≤ lim.space)
    (hspace : powers+(W+1)≤ lim.space)
    (hword : ((m+2^(W+1)+16 : ℕ) : ℤ)≤ lim.word)
    (hvalues : ∀ i < n, |scan i|≤ U) (hbad : |bad|≤ U) (hsign : |sign|≤1)
    (hvalueWord : 2*(U : ℤ)+3≤ lim.word)
    (hread : ∀ i < n, μ (a+i)=scan i) (htarget : ∀ j < m, μ (b+j)=target j)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i j, i< j → j< m → target i< target j)
    (hL : L≤ W) (hm : m<2^L) (hd : d+L+2≤ lim.depth) :
    Meets lim P pMain d [a,n,b,m,powers,L,bad,sign] μ (time n L)
      (fun r ν => r=(flag scan target m n bad sign : ℤ) ∧ ν=μ) := by
  have htargetSorted : ∀ i j, i≤ j → j< m → target i≤ target j := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · exact (hsorted i j hlt hj).le
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBandLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBandLookup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := n*(LightBandLookup.time L+200)+20)
    (Q := Inv μ a n b m powers L bad sign scan target n)
    (Inv μ a n b m powers L bad sign scan target) n (LightBandLookup.time L+150)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,?_⟩
    simp [update_frame_setLocal]
    change frame [(a : ℤ),n,b,m,powers,L,bad,sign,0,0]=
      frame ([(a : ℤ),n,b,m,powers,L,bad,sign,0,0]++[0,0])
    exact (frame_append_zeros _ 2).symm
  case round =>
    rintro j _ hj _ ⟨q,r,rfl⟩
    have hRead := hread j hj
    have hprod : |sign*scan j|≤ U := by
      rw [abs_mul]
      exact (mul_le_mul hsign (hvalues j hj) (abs_nonneg _) (by omega)).trans_eq (one_mul _)
    have hquery : |sign*scan j+bad|≤2*(U : ℤ) :=
      (abs_add_le _ _).trans (by linarith [hprod,hbad])
    have hQueryBounds := abs_le.mp hquery
    have hProdBounds := abs_le.mp hprod
    have hSignBounds := abs_le.mp hsign
    have hBadBounds := abs_le.mp hbad
    have hc := LightBandLookup.meets (d := d+1) (x := sign*scan j+bad) hlookup hsearch μ target target hw hb hb hspace hword
      htarget htarget hpowers htargetSorted hL hm (by omega)
    have hflag := flag_le_one scan target m j bad sign
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (sign*scan j+bad) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hRead, LightBandLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hRead, LightBandLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hRead, LightBandLookup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBandLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBandLookup.time] <;> omega)
      on_goal -1 => (rintro out ν ⟨hout,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst ν
    have hresult := LightBandLookup.result_le target target m (sign*scan j+bad) htargetSorted
    have hpos := lookup_positive_iff target m (sign*scan j+bad) hsorted
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ)<(LightBandLookup.result target target m (sign*scan j+bad) : ℤ)) (fun hp => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hout, LightBandLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hout, LightBandLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hout, LightBandLookup.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hcurrent : ∃ k < m, target k=sign*scan j+bad := hpos.mp (by exact_mod_cast hp)
      have hnext : flag scan target m (j+1) bad sign=1 := by
        unfold flag
        rw [if_pos ((hit_succ scan target m j bad sign).mpr (Or.inr hcurrent))]
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBandLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBandLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBandLookup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,sign*scan j+bad,out,?_⟩
      simp [update_frame_setLocal,hnext]
    · have hcurrent : ¬∃ k < m, target k=sign*scan j+bad := fun hh => hn (by exact_mod_cast hpos.mpr hh)
      have hnext : flag scan target m (j+1) bad sign=flag scan target m j bad sign := by
        simp only [flag,hit_succ,or_false,hcurrent]
      refine Ends.skip ⟨by simp,sign*scan j+bad,out,?_⟩
      simp [update_frame_setLocal,hnext]
  case done => intro σ _ hshape; exact hshape
  case bound =>
    rintro j _ hj _ ⟨q,r,rfl⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨q,r,rfl⟩
    have hf := flag_le_one scan target m n bad sign
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (flag scan target m n bad sign : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,rfl⟩

def program : Program := [body 1,LightBandLookup.body 2,LightBandLookup.searchBody 2]

end ThreeSum.LightColoredTwoSum
end

section
/-! unit: Submission.ThreeSum.LightOriginalBucketFilter (from Submission/Submission/ThreeSum/LightOriginalBucketFilter.lean) -/

/-! Actual filtering of original record indices by physical hash-bucket size. -/
noncomputable section
namespace ThreeSum.LightOriginalBucketFilter
open Light
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 10000

def good (keys counts : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).filter fun i => counts (keys i)=1
def bad (keys counts : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).filter fun i => counts (keys i)≠1

def cells (xs : List ℕ) : List ℤ := xs.map (fun i => (i : ℤ))

@[simp] theorem good_zero (keys counts : ℕ → ℕ) : good keys counts 0=[] := rfl
@[simp] theorem bad_zero (keys counts : ℕ → ℕ) : bad keys counts 0=[] := rfl

theorem lengths (keys counts : ℕ → ℕ) (n : ℕ) :
    (good keys counts n).length≤ n ∧ (bad keys counts n).length≤ n := by
  constructor <;> apply (List.length_filter_le _ _).trans_eq (List.length_range : (List.range n).length=n)

theorem good_succ (keys counts : ℕ → ℕ) (n : ℕ) :
    good keys counts (n+1)=good keys counts n++if counts (keys n)=1 then [n] else [] := by
  by_cases h : counts (keys n)=1 <;> simp [good,List.range_succ,List.filter_append,h]

theorem bad_succ (keys counts : ℕ → ℕ) (n : ℕ) :
    bad keys counts (n+1)=bad keys counts n++if counts (keys n)=1 then [] else [n] := by
  by_cases h : counts (keys n)=1 <;> simp [bad,List.range_succ,List.filter_append,h]

def roundBody : Stmt :=
  (Stmt.seq (
  .set 8 (M ((Expr.op Op.add (v 0 ) ( v 7)))) ) (Stmt.seq (
  .set 9 (M ((Expr.op Op.add (v 2 ) ( v 8)))) ) (
  .ite ((Cond.eq (v 9 ) ( k 1)))
    ((Stmt.seq (.store ((Expr.op Op.add (v 4 ) ( v 5))) (v 7) ) ( .set 5 ((Expr.op Op.add (v 5 ) ( k 1))))))
    ((Stmt.seq (.store ((Expr.op Op.add (Expr.op Op.add (v 4 ) ( v 1 )) ( v 6))) (v 7) ) ( .set 6 ((Expr.op Op.add (v 6 ) ( k 1))))))
)))

def body : Stmt := Stmt.seq (.set 5 (k 0)) (Stmt.seq (.set 6 (k 0)) (Stmt.seq (.for 7 (v 1) roundBody) (.set 0 (v 6))))
def time (n : ℕ) : ℕ := 200*n+100

def Inv (μ : ℕ → ℤ) (keyBase n hist q out : ℕ) (keys counts : ℕ → ℕ) (i : ℕ) (σ : State) : Prop :=
  ∃ key count : ℤ, ∃ ν : ℕ → ℤ,
    σ=⟨frame [keyBase,n,hist,q,out,(good keys counts i).length,(bad keys counts i).length,i,key,count],ν⟩ ∧
    Seg ν out (cells (good keys counts i)) ∧ Seg ν (out+n) (cells (bad keys counts i)) ∧
    SameOutside μ ν out (2*n)

variable {lim : Limits} {P : Program}

theorem meets {pMain keyBase n hist q out d : ℕ} (hmain : P[pMain]?=some body)
    (μ : ℕ → ℤ) (keys counts : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word)
    (hkeysSpace : keyBase+n≤ out) (hhistSpace : hist+q≤ out) (hout : out+2*n≤ lim.space)
    (hkeys : ∀ i < n, keys i< q)
    (hread : ∀ i < n, μ (keyBase+i)=(keys i : ℤ))
    (hcounts : ∀ k < q, μ (hist+k)=(counts k : ℤ))
    (hcountWord : ∀ k < q, (counts k : ℤ)≤ lim.word)
    (hone : (1 : ℤ)≤ lim.word) :
    Meets lim P pMain d [keyBase,n,hist,q,out] μ (time n)
      (fun r ν => r=((bad keys counts n).length : ℤ) ∧
        Seg ν out (cells (good keys counts n)) ∧ Seg ν (out+n) (cells (bad keys counts n)) ∧
        SameOutside μ ν out (2*n)) := by
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 200*n+30)
    (Q := Inv μ keyBase n hist q out keys counts n)
    (Inv μ keyBase n hist q out keys counts) n 150
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,μ,?_,Seg.nil,Seg.nil,SameOn.refl⟩
    simp [update_frame_setLocal]
    change frame [(keyBase : ℤ),n,hist,q,out,0,0,0]=
      frame ([(keyBase : ℤ),n,hist,q,out,0,0,0]++[0,0])
    exact (frame_append_zeros _ 2).symm
  case round =>
    rintro i _ hi _ ⟨key,count,ν,rfl,hGood,hBad,H⟩
    have hg := (lengths keys counts i).1
    have hb := (lengths keys counts i).2
    have hk := hkeys i hi
    have hKeyRead : ν (keyBase+i)=(keys i : ℤ) := by rw [H _ (Or.inl (by omega)),hread i hi]
    have hCountRead : ν (hist+keys i)=(counts (keys i) : ℤ) := by rw [H _ (Or.inl (by omega)),hcounts _ hk]
    have hCountWord := hcountWord _ hk
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (keys i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hKeyRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hKeyRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hKeyRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (counts (keys i) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hCountRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hCountRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hCountRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (counts (keys i)=1) (fun hc => ?_) (fun hnc => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hGoodNext : good keys counts (i+1)=good keys counts i++[i] := by simp [good_succ,hc]
      have hBadNext : bad keys counts (i+1)=bad keys counts i := by simp [bad_succ,hc]
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out+(good keys counts i).length) (i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((good keys counts i).length+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(keys i : ℤ),(counts (keys i) : ℤ),
        Function.update ν (out+(good keys counts i).length) (i : ℤ),?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,hGoodNext,hBadNext]
      · simpa [hGoodNext,cells,List.map_append] using hGood.snoc (i : ℤ)
      · rw [hBadNext]
        exact hBad.update_out (Or.inl (by omega)) _
      · exact H.update ⟨by omega,by omega⟩ _
    · have hGoodNext : good keys counts (i+1)=good keys counts i := by simp [good_succ,hnc]
      have hBadNext : bad keys counts (i+1)=bad keys counts i++[i] := by simp [bad_succ,hnc]
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (out+n+(bad keys counts i).length) (i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((bad keys counts i).length+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(keys i : ℤ),(counts (keys i) : ℤ),
        Function.update ν (out+n+(bad keys counts i).length) (i : ℤ),?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,hGoodNext,hBadNext]
      · rw [hGoodNext]
        exact hGood.update_out (Or.inr (by simp [cells]; omega)) _
      · simpa [hBadNext,cells,List.map_append] using hBad.snoc (i : ℤ)
      · exact H.update ⟨by omega,by omega⟩ _
  case done => intro σ _ H; exact H
  case bound =>
    rintro i _ hi _ ⟨key,count,ν,rfl,hGood,hBad,H⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨key,count,ν,rfl,hGood,hBad,H⟩
    have hb := (lengths keys counts n).2
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((bad keys counts n).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,hGood,hBad,H⟩

end ThreeSum.LightOriginalBucketFilter
end

section
/-! unit: Submission.ThreeSum.LightDeletedTwoSum (from Submission/Submission/ThreeSum/LightDeletedTwoSum.lean) -/

/-! Exact two-sum cleanup over a physically stored list of deleted ORIGINAL record indices. -/
noncomputable section
namespace ThreeSum.LightDeletedTwoSum
open Light ThreeSum.LightSubsetAddress
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 12000

def Hit (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN j : ℕ) (sign : ℤ) : Prop :=
  ∃ i < j, LightColoredTwoSum.Hit scan target targetN scanN (values (ids i)) sign

def flag (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN j : ℕ) (sign : ℤ) : ℕ :=
  if Hit ids values scan target targetN scanN j sign then 1 else 0

@[simp] theorem flag_zero (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN : ℕ) (sign : ℤ) :
    flag ids values scan target targetN scanN 0 sign=0 := by simp [flag,Hit]

theorem flag_le_one (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN j : ℕ) (sign : ℤ) :
    flag ids values scan target targetN scanN j sign≤1 := by unfold flag; split <;> omega

theorem hit_succ (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (targetN scanN j : ℕ) (sign : ℤ) :
    Hit ids values scan target targetN scanN (j+1) sign ↔
      Hit ids values scan target targetN scanN j sign ∨
        LightColoredTwoSum.Hit scan target targetN scanN (values (ids j)) sign := by
  unfold Hit
  constructor
  · rintro ⟨i,hi,hh⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inl ⟨i,hi,hh⟩
    · exact Or.inr hh
  · rintro (⟨i,hi,hh⟩ | hh)
    · exact ⟨i,by omega,hh⟩
    · exact ⟨j,by omega,hh⟩

def roundBody (pTwoSum : ℕ) : Stmt :=
  (Stmt.seq (
  .set 13 (M ((Expr.op Op.add (v 0 ) ( v 12)))) ) (Stmt.seq (
  .set 14 (M ((Expr.op Op.add (v 2 ) ( v 13)))) ) (Stmt.seq (
  .call pTwoSum [v 4,v 5,v 6,v 7,v 8,v 9,v 14,v 10] 15 ) (
  .ite ((Cond.lt (k 0 ) ( v 15))) (.set 11 (k 1)) .skip
))))

def body (pTwoSum : ℕ) : Stmt := Stmt.seq (.set 11 (k 0)) (Stmt.seq (.for 12 (v 1) (roundBody pTwoSum)) (.set 0 (v 11)))
def time (badN scanN L : ℕ) : ℕ := badN*(LightColoredTwoSum.time scanN L+200)+100

def Inv (μ : ℕ → ℤ) (badBase badN valuesBase originalN scanBase scanN targetBase targetN powers L : ℕ)
    (sign : ℤ) (ids : ℕ → ℕ) (values scan target : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ index bad result : ℤ,
    σ=⟨frame [badBase,badN,valuesBase,originalN,scanBase,scanN,targetBase,targetN,powers,L,sign,
      flag ids values scan target targetN scanN j sign,j,index,bad,result],μ⟩

variable {lim : Limits} {P : Program}

theorem meets {pMain pTwoSum pLookup pSearch badBase badN valuesBase originalN scanBase scanN targetBase targetN
    powers W L U d : ℕ} (sign : ℤ)
    (hmain : P[pMain]?=some (body pTwoSum))
    (htwo : P[pTwoSum]?=some (LightColoredTwoSum.body pLookup))
    (hlookup : P[pLookup]?=some (LightBandLookup.body pSearch))
    (hsearch : P[pSearch]?=some (LightBandLookup.searchBody pSearch))
    (μ : ℕ → ℤ) (ids : ℕ → ℕ) (values scan target : ℕ → ℤ)
    (hw : (lim.space : ℤ)≤ lim.word)
    (hbadSpace : badBase+badN≤ lim.space) (hvaluesSpace : valuesBase+originalN≤ lim.space)
    (hscanSpace : scanBase+scanN≤ lim.space) (htargetSpace : targetBase+targetN≤ lim.space)
    (hspace : powers+(W+1)≤ lim.space)
    (hword : ((targetN+2^(W+1)+16 : ℕ) : ℤ)≤ lim.word)
    (hids : ∀ i < badN, ids i< originalN) (hreadIds : ∀ i < badN, μ (badBase+i)=(ids i : ℤ))
    (hvalues : ∀ i < originalN, |values i|≤ U) (hreadValues : ∀ i < originalN, μ (valuesBase+i)=values i)
    (hscan : ∀ i < scanN, |scan i|≤ U) (hreadScan : ∀ i < scanN, μ (scanBase+i)=scan i)
    (hreadTarget : ∀ i < targetN, μ (targetBase+i)=target i)
    (hsign : |sign|≤1) (hvalueWord : 2*(U : ℤ)+3≤ lim.word)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i j, i< j → j< targetN → target i< target j)
    (hL : L≤ W) (htargetN : targetN<2^L) (hd : d+L+3≤ lim.depth) :
    Meets lim P pMain d [badBase,badN,valuesBase,originalN,scanBase,scanN,targetBase,targetN,powers,L,sign] μ
      (time badN scanN L)
      (fun r ν => r=(flag ids values scan target targetN scanN badN sign : ℤ) ∧ ν=μ) := by
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColoredTwoSum.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColoredTwoSum.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := badN*(LightColoredTwoSum.time scanN L+200)+20)
    (Q := Inv μ badBase badN valuesBase originalN scanBase scanN targetBase targetN powers L sign ids values scan target badN)
    (Inv μ badBase badN valuesBase originalN scanBase scanN targetBase targetN powers L sign ids values scan target)
    badN (LightColoredTwoSum.time scanN L+150)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,0,?_⟩
    simp [update_frame_setLocal]
    change frame [(badBase : ℤ),badN,valuesBase,originalN,scanBase,scanN,targetBase,targetN,powers,L,sign,0,0]=
      frame ([(badBase : ℤ),badN,valuesBase,originalN,scanBase,scanN,targetBase,targetN,powers,L,sign,0,0]++[0,0,0])
    exact (frame_append_zeros _ 3).symm
  case round =>
    rintro j _ hj _ ⟨index,bad,result,rfl⟩
    have hid := hids j hj
    have hIdRead := hreadIds j hj
    have hValueRead := hreadValues _ hid
    have hValueBounds := abs_le.mp (hvalues _ hid)
    have hf := flag_le_one ids values scan target targetN scanN j sign
    have hc := LightColoredTwoSum.meets (d := d+1) (values (ids j)) sign htwo hlookup hsearch μ scan target
      hw hscanSpace htargetSpace hspace hword hscan (hvalues _ hid) hsign hvalueWord
      hreadScan hreadTarget hpowers hsorted hL htargetN (by omega)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (ids j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hIdRead, LightColoredTwoSum.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hIdRead, LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hIdRead, LightColoredTwoSum.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (values (ids j)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hValueRead, LightColoredTwoSum.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hValueRead, LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hValueRead, LightColoredTwoSum.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColoredTwoSum.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColoredTwoSum.time] <;> omega)
      on_goal -1 => (rintro out ν ⟨hout,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst ν
    have hfound := LightColoredTwoSum.flag_le_one scan target targetN scanN (values (ids j)) sign
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ)<(LightColoredTwoSum.flag scan target targetN scanN (values (ids j)) sign : ℤ)) (fun hp => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hout, LightColoredTwoSum.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hout, LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hout, LightColoredTwoSum.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hcurrent : LightColoredTwoSum.Hit scan target targetN scanN (values (ids j)) sign := by
        by_contra hh
        simp [LightColoredTwoSum.flag,hh] at hp
      have hnext : flag ids values scan target targetN scanN (j+1) sign=1 := by
        unfold flag
        rw [if_pos ((hit_succ ids values scan target targetN scanN j sign).mpr (Or.inr hcurrent))]
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightColoredTwoSum.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightColoredTwoSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightColoredTwoSum.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,(ids j : ℤ),values (ids j),out,?_⟩
      simp [update_frame_setLocal,hnext]
    · have hcurrent : ¬LightColoredTwoSum.Hit scan target targetN scanN (values (ids j)) sign := by
        intro hh
        simp [LightColoredTwoSum.flag,hh] at hn
      have hnext : flag ids values scan target targetN scanN (j+1) sign=flag ids values scan target targetN scanN j sign := by
        simp only [flag,hit_succ,or_false,hcurrent]
      refine Ends.skip ⟨by simp,(ids j : ℤ),values (ids j),out,?_⟩
      simp [update_frame_setLocal,hnext]
  case done => intro σ _ hshape; exact hshape
  case bound =>
    rintro j _ hj _ ⟨index,bad,result,rfl⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨index,bad,result,rfl⟩
    have hf := flag_le_one ids values scan target targetN scanN badN sign
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (flag ids values scan target targetN scanN badN sign : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,rfl⟩

def program : Program := [body 1,LightColoredTwoSum.body 2,LightBandLookup.body 3,LightBandLookup.searchBody 3]

end ThreeSum.LightDeletedTwoSum
end

section
/-! unit: Submission.ThreeSum.LightPolynomialCoefficient (from Submission/Submission/ThreeSum/LightPolynomialCoefficient.lean) -/

/-! A physical coefficient-array convolution loop.  Arrays store natural
coefficient representatives; a single costed remainder gives the Fp coefficient. -/
namespace ThreeSum.LightPolynomialCoefficient
open Light Finset

def term (f g : ℕ → ℕ) (m k i : ℕ) : ℕ :=
  if i≤ k ∧ k-i< m then f i*g (k-i) else 0

def rawCoefficient (f g : ℕ → ℕ) (n m k : ℕ) : ℕ :=
  ∑ i ∈ range n, term f g m k i

def coefficient (p : ℕ) (f g : ℕ → ℕ) (n m k : ℕ) : ℕ :=
  rawCoefficient f g n m k % p

@[simp] theorem raw_zero (f g : ℕ → ℕ) (m k : ℕ) : rawCoefficient f g 0 m k=0 := by
  simp [rawCoefficient]

theorem raw_succ (f g : ℕ → ℕ) (j m k : ℕ) :
    rawCoefficient f g (j+1) m k=rawCoefficient f g j m k+term f g m k j :=
  sum_range_succ _ _

theorem raw_bound (f g : ℕ → ℕ) {n m k j p : ℕ}
    (hf : ∀ i < n, f i< p) (hg : ∀ i < m, g i< p) (hj : j≤ n) :
    rawCoefficient f g j m k≤ j*p^2 := by
  unfold rawCoefficient
  calc
    ∑ i ∈ range j, term f g m k i≤∑ _i ∈ range j, p^2 := by
      apply sum_le_sum
      intro i hi
      unfold term
      split_ifs with h
      · have hfi := hf i ((mem_range.mp hi).trans_le hj)
        have hgi := hg (k-i) h.2
        nlinarith
      · omega
    _ = _ := by simp

def loopBody : Stmt :=
  .ite ((Cond.le (v 6 ) ( v 4)))
    (.ite ((Cond.lt ((Expr.op Op.sub (v 4 ) ( v 6)) ) ( v 3)))
      (.set 5 ((Expr.op Op.add (v 5 ) ( (Expr.op Op.mul (M ((Expr.op Op.add (v 0 ) ( v 6))) ) ( M ((Expr.op Op.add (v 1 ) ( ((Expr.op Op.sub (v 4 ) ( v 6))))))))))))
      .skip)
    .skip

def body : Stmt := Stmt.seq (.set 5 (k 0)) (Stmt.seq (.for 6 (v 2) loopBody) (.set 0 (v 5)))
def time (n : ℕ) : ℕ := 100*n+30

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem meets {proc srcA srcB n m k p : ℕ}
    (hp : P[proc]?=some body) (μ : ℕ → ℤ) (f g : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word)
    (hA : srcA+n≤ lim.space) (hB : srcB+m≤ lim.space)
    (hreadA : ∀ i < n, μ (srcA+i)=(f i : ℤ))
    (hreadB : ∀ i < m, μ (srcB+i)=(g i : ℤ))
    (hf : ∀ i < n, f i< p) (hg : ∀ i < m, g i< p)
    (hword : (((n+1)*(p+1)^2+k+m+10 : ℕ) : ℤ)≤ lim.word) :
    Meets lim P proc depth [srcA,srcB,n,m,k] μ (time n)
      (fun r ν => r=(rawCoefficient f g n m k : ℤ) ∧ ν=μ) := by
  have hb (z : ℕ) (hz : z≤(n+1)*(p+1)^2+k+m+10) : (z : ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr hz).trans hword
  have hkw := hb k (by omega)
  have hmw := hb m (by omega)
  have hnp : n*p^2≤(n+1)*(p+1)^2+k+m+10 := by
    calc
      n*p^2≤(n+1)*(p+1)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ _ := by omega
  have hfit (j : ℕ) (hj : j≤ n) : (rawCoefficient f g j m k : ℤ)≤ lim.word :=
    hb _ ((raw_bound f g hf hg hj).trans ((Nat.mul_le_mul_right (p^2) hj).trans hnp))
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 100*n+6)
    (Q := fun σ => σ=⟨frame [srcA,srcB,n,m,k,rawCoefficient f g n m k,n],μ⟩)
    (fun j σ => σ=⟨frame [srcA,srcB,n,m,k,rawCoefficient f g j m k,j],μ⟩)
    n 80 ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start => simp [raw_zero,update_frame_setLocal]
  case round =>
    rintro j _ hj _ rfl
    have hsum0 := hfit j (by omega)
    have hsum1 := hfit (j+1) (by omega)
    unfold loopBody
    refine Ends.iteLast ?_ ?_ (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    · intro hle
      have hjk : j≤ k := by
        have hh : (j : ℤ)<(k : ℤ)+1 := by simpa using hle
        omega
      have hsub : (k : ℤ)-(j : ℤ)=((k-j : ℕ) : ℤ) := (Int.natCast_sub hjk).symm
      refine Ends.iteLast ?_ ?_ (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsub] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
      · intro hlt
        have hkm : k-j< m := by
          have hh : ((k-j : ℕ) : ℤ)<(m : ℤ) := by
            simpa only [Cond.Holds,Expr.val,Op.eval,frame,List.getD_cons_zero,List.getD_cons_succ,hsub] using hlt
          exact_mod_cast hh
        have hrA := hreadA j hj
        have hrB := hreadB (k-j) hkm
        have hf' := hf j hj
        have hg' := hg (k-j) hkm
        have hprod : f j*g (k-j)≤ n*p^2 := by nlinarith
        have hprodWord := hb (f j*g (k-j)) (hprod.trans hnp)
        have hsucc : rawCoefficient f g (j+1) m k=rawCoefficient f g j m k+f j*g (k-j) := by
          rw [raw_succ,term,if_pos ⟨hjk,hkm⟩]
        have hsuccZ : (rawCoefficient f g j m k : ℤ)+(f j : ℤ)*(g (k-j) : ℤ)=(rawCoefficient f g (j+1) m k : ℤ) := by exact_mod_cast hsucc.symm
        refine Ends.setLast ?_ (hs := by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrA, hrB, hsub, ←hsucc] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
        simp [hrA,hrB,hsub,hsuccZ,update_frame_setLocal]
      · intro hlt
        have hkm : ¬k-j< m := by
          have hh : ¬((k-j : ℕ) : ℤ)<(m : ℤ) := by
            simpa only [Cond.Holds,Expr.val,Op.eval,frame,List.getD_cons_zero,List.getD_cons_succ,hsub] using hlt
          exact_mod_cast hh
        have hsame : rawCoefficient f g (j+1) m k=rawCoefficient f g j m k := by
          simp [raw_succ,term,hkm]
        exact Ends.skip (by simp [hsame,update_frame_setLocal])
    · intro hle
      have hjk : ¬j≤ k := by
        have hh : (k : ℤ)+1≤(j : ℤ) := by simpa using hle
        omega
      have hsame : rawCoefficient f g (j+1) m k=rawCoefficient f g j m k := by
        simp [raw_succ,term,hjk]
      exact Ends.skip (by simp [hsame,update_frame_setLocal])
  case done => intro σ hcounter hshape; exact hshape
  case bound => rintro j _ hj _ rfl; ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    intro σ hshape
    rw [hshape]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rawCoefficient f g n m k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

def reducedBody (pRaw pDigit : ℕ) : Stmt :=
  (Stmt.seq (
  .call pRaw [v 0,v 1,v 2,v 3,v 4] 6 ) (
  .call pDigit [v 6,k 1,v 5] 0
))

def reducedTime (n p : ℕ) : ℕ := time n+40*(n*p^2+1)+200

theorem reduced_meets {proc pRaw pDigit pDivide srcA srcB n m k p : ℕ}
    (hp : P[proc]?=some (reducedBody pRaw pDigit))
    (hraw : P[pRaw]?=some body)
    (hdigit : P[pDigit]?=some (LightRadixDigit.body pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (μ : ℕ → ℤ) (f g : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word) (hd : depth+1< lim.depth)
    (hA : srcA+n≤ lim.space) (hB : srcB+m≤ lim.space)
    (hreadA : ∀ i < n, μ (srcA+i)=(f i : ℤ))
    (hreadB : ∀ i < m, μ (srcB+i)=(g i : ℤ))
    (hf : ∀ i < n, f i< p) (hg : ∀ i < m, g i< p)
    (hword : ((20*((n+1)*(p+1)^2+k+m+10) : ℕ) : ℤ)≤ lim.word) :
    Meets lim P proc depth [srcA,srcB,n,m,k,p] μ (reducedTime n p)
      (fun r ν => r=(coefficient p f g n m k : ℤ) ∧ ν=μ) := by
  have hrawBound := raw_bound f g hf hg (j := n) le_rfl (k := k)
  have hwordRaw : (((n+1)*(p+1)^2+k+m+10 : ℕ) : ℤ)≤ lim.word := by omega
  have hbase : n*p^2≤(n+1)*(p+1)^2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
  have hwordDigit : (LightRadixDigit.word (rawCoefficient f g n m k) 1 p : ℤ)≤ lim.word := by
    apply le_trans (Int.ofNat_le.mpr ?_) hword
    unfold LightRadixDigit.word
    nlinarith [Nat.le_refl ((n+1)*(p+1)^2)]
  have hval : ((rawCoefficient f g n m k : ℕ) : ℤ)≤ lim.word := by
    unfold LightRadixDigit.word at hwordDigit
    omega
  have hpWord : (p : ℤ)≤ lim.word := by
    unfold LightRadixDigit.word at hwordDigit
    omega
  have hone : (1 : ℤ)≤ lim.word := by omega
  have htimeDigit : LightRadixDigit.time (rawCoefficient f g n m k)≤40*(n*p^2+1)+100 := by
    unfold LightRadixDigit.time
    omega
  apply Meets.of_body hp
  unfold reducedBody reducedTime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((meets (depth := depth+1) hraw μ f g hw hA hB hreadA hreadB hf hg hwordRaw) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (meets (depth := depth+1) hraw μ f g hw hA hB hreadA hreadB hf hg hwordRaw) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      on_goal -1 => (rintro r ν ⟨hr,hν⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν
  subst r
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightRadixDigit.meets (d := depth+1) hdigit hdivide μ hd hwordDigit) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightRadixDigit.meets (d := depth+1) hdigit hdivide μ hd hwordDigit) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightRadixDigit.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightRadixDigit.time] <;> omega)
      on_goal -1 => (rintro r ν ⟨hr,hν⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν
  subst r
  simp [coefficient]

end ThreeSum.LightPolynomialCoefficient
end

section
/-! unit: Submission.ThreeSum.LightPolynomialProductCheck (from Submission/Submission/ThreeSum/LightPolynomialProductCheck.lean) -/

namespace ThreeSum.LightPolynomialProductCheck
open Light
noncomputable local instance (Q : Prop) : Decidable Q := Classical.propDecidable Q

abbrev coefficient := LightPolynomialCoefficient.coefficient

def Valid (p : ℕ) (f g expected : ℕ → ℕ) (n m len : ℕ) : Prop :=
  ∀ k < len, expected k=coefficient p f g n m k

theorem valid_succ (p : ℕ) (f g expected : ℕ → ℕ) (n m len : ℕ) :
    Valid p f g expected n m (len+1) ↔
      Valid p f g expected n m len ∧ expected len=coefficient p f g n m len := by
  constructor
  · intro h; exact ⟨fun k hk => h k (by omega),h len (by omega)⟩
  · rintro ⟨h,he⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact h k hk
    · exact he

noncomputable def flag (p : ℕ) (f g expected : ℕ → ℕ) (n m len : ℕ) : ℤ :=
  if Valid p f g expected n m len then 1 else 0

theorem flag_zero (p : ℕ) (f g expected : ℕ → ℕ) (n m : ℕ) :
    flag p f g expected n m 0=1 := by simp [flag,Valid]

theorem flag_bounds (p : ℕ) (f g expected : ℕ → ℕ) (n m len : ℕ) :
    0≤ flag p f g expected n m len ∧ flag p f g expected n m len≤1 := by
  unfold flag
  split_ifs <;> omega

def roundBody (pCoefficient : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCoefficient [v 0,v 1,v 3,v 4,v 8,v 6] 9 ) (
  .ite (.eq (v 9) (M ((Expr.op Op.add (v 2 ) ( v 8))))) .skip (.set 7 (k 0))
))

def body (pCoefficient : ℕ) : Stmt :=
  (Stmt.seq (
  .set 7 (k 1) ) (Stmt.seq ( .for 8 (v 5) (roundBody pCoefficient) ) ( .set 0 (v 7)
)))

def time (n p len : ℕ) : ℕ := len*(LightPolynomialCoefficient.reducedTime n p+100)+30

def Inv (μ : ℕ → ℤ) (srcA srcB dst n m len p : ℕ) (f g expected : ℕ → ℕ)
    (i : ℕ) (σ : State) : Prop :=
  ∃ r : ℤ, σ=⟨frame [srcA,srcB,dst,n,m,len,p,flag p f g expected n m i,i,r],μ⟩

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem meets {proc pCoefficient pRaw pDigit pDivide srcA srcB dst n m len p : ℕ}
    (hp : P[proc]?=some (body pCoefficient))
    (hcoeff : P[pCoefficient]?=some (LightPolynomialCoefficient.reducedBody pRaw pDigit))
    (hraw : P[pRaw]?=some LightPolynomialCoefficient.body)
    (hdigit : P[pDigit]?=some (LightRadixDigit.body pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (μ : ℕ → ℤ) (f g expected : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word) (hd : depth+2< lim.depth)
    (hA : srcA+n≤ lim.space) (hB : srcB+m≤ lim.space) (hD : dst+len≤ lim.space)
    (hreadA : ∀ i < n, μ (srcA+i)=(f i : ℤ))
    (hreadB : ∀ i < m, μ (srcB+i)=(g i : ℤ))
    (hreadD : ∀ i < len, μ (dst+i)=(expected i : ℤ))
    (hf : ∀ i < n, f i< p) (hg : ∀ i < m, g i< p)
    (hword : ((20*((n+1)*(p+1)^2+len+m+10) : ℕ) : ℤ)≤ lim.word) :
    Meets lim P proc depth [srcA,srcB,dst,n,m,len,p] μ (time n p len)
      (fun r ν => r=flag p f g expected n m len ∧ ν=μ) := by
  have hpp : (p : ℤ)≤ lim.word := by
    have hh : p≤20*((n+1)*(p+1)^2+len+m+10) := by nlinarith
    exact (Int.ofNat_le.mpr hh).trans hword
  have hone : (1 : ℤ)≤ lim.word := by omega
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := len*(LightPolynomialCoefficient.reducedTime n p+100)+6)
    (Q := Inv μ srcA srcB dst n m len p f g expected len)
    (Inv μ srcA srcB dst n m len p f g expected) len
    (LightPolynomialCoefficient.reducedTime n p+90) ?start ?round ?done ?bound) ?finish
  case start =>
    refine ⟨0,?_⟩
    simp only [flag_zero]
    exact congrArg (fun loc => (⟨loc,μ⟩ : State))
      ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
  case round =>
    rintro j _ hj _ ⟨old,rfl⟩
    have hwordJ : ((20*((n+1)*(p+1)^2+j+m+10) : ℕ) : ℤ)≤ lim.word := by omega
    have hbudget : (coefficient p f g n m j : ℤ)≤ lim.word := by
      have hh : coefficient p f g n m j≤ LightPolynomialCoefficient.rawCoefficient f g n m j := Nat.mod_le _ _
      have hb := LightPolynomialCoefficient.raw_bound f g hf hg (j := n) le_rfl (k := j)
      have hfit : n*p^2≤20*((n+1)*(p+1)^2+len+m+10) := by
        have hh : n*p^2≤(n+1)*(p+1)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
        omega
      exact (Int.ofNat_le.mpr (hh.trans (hb.trans hfit))).trans hword
    have hflags := flag_bounds p f g expected n m j
    have hflags' := flag_bounds p f g expected n m (j+1)
    have hread := hreadD j hj
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightPolynomialCoefficient.reduced_meets (depth := depth+1) hcoeff hraw hdigit hdivide μ f g hw (by omega) hA hB hreadA hreadB hf hg hwordJ) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightPolynomialCoefficient.reduced_meets (depth := depth+1) hcoeff hraw hdigit hdivide μ f g hw (by omega) hA hB hreadA hreadB hf hg hwordJ) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPolynomialCoefficient.reducedTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightPolynomialCoefficient.reducedTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightPolynomialCoefficient.reducedTime] <;> omega)
      on_goal -1 => (rintro result ν ⟨hresult,hν⟩; try with_unfolding_none refine Ends.skip ?_))
    subst ν
    subst result
    refine Ends.iteLast ?_ ?_ (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    · intro heq
      have he : expected j=coefficient p f g n m j := by
        have hh : (coefficient p f g n m j : ℤ)=(expected j : ℤ) := by simpa [hread] using heq
        exact_mod_cast hh.symm
      have hflag : flag p f g expected n m (j+1)=flag p f g expected n m j := by
        simp [flag,valid_succ,he]
      exact Ends.skip ⟨by simp,(coefficient p f g n m j : ℤ),by simp [hflag,update_frame_setLocal]⟩
    · intro hneq
      have he : expected j≠coefficient p f g n m j := by
        intro he
        apply hneq
        simp [hread,he]
      have hflag : flag p f g expected n m (j+1)=0 := by simp [flag,valid_succ,he]
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp,(coefficient p f g n m j : ℤ),by simp [hflag,update_frame_setLocal]⟩
  case done => rintro _ _ h; exact h
  case bound => rintro j _ _ _ ⟨r,rfl⟩; ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case finish =>
    rintro _ ⟨r,rfl⟩
    have hf := flag_bounds p f g expected n m len
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (flag p f g expected n m len) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

end ThreeSum.LightPolynomialProductCheck
end

section
/-! unit: Submission.ThreeSum.LightExtensionFactorCheck (from Submission/Submission/ThreeSum/LightExtensionFactorCheck.lean) -/

namespace ThreeSum.LightExtensionFactorCheck
open Light

/-- Decode two monic factor codes, then compare their full product to the
candidate polynomial.  The caller supplies the actual candidate coefficients. -/
def body (pDecode pCheck : ℕ) : Stmt :=
  (Stmt.seq (
  .set 9 ((Expr.op Op.mul (k 2 ) ( v 3))) ) (Stmt.seq (
  .call pDecode [v 9,v 2,v 0,v 5,k 0,k 1,v 7,v 9] 10 ) (Stmt.seq (
  .call pDecode [v 9,v 2,v 1,v 5,k 0,k 1,v 8,v 9] 10 ) (
  .call pCheck [v 7,v 8,v 6,(Expr.op Op.add (v 4 ) ( k 1)),(Expr.op Op.add ((Expr.op Op.sub (v 3 ) ( v 4)) ) ( k 1)),v 9,v 2] 0
))))

def digits (p code : ℕ) (i : ℕ) : ℕ := LightCoefficientDecode.digit p code i

def time (d e p u v : ℕ) : ℕ := LightCoefficientDecode.time (2*d) u+
  LightCoefficientDecode.time (2*d) v+LightPolynomialProductCheck.time (e+1) p (2*d)+300

def word (d e p u v : ℕ) : ℕ := LightCoefficientDecode.word (2*d) p u 0 1+
  LightCoefficientDecode.word (2*d) p v 0 1+
  20*((e+2)*(p+1)^2+2*d+(d-e+1)+10)+100

structure Procs (P : Program) (main : ℕ) where
  decode : ℕ
  check : ℕ
  digit : ℕ
  divide : ℕ
  coefficient : ℕ
  raw : ℕ
  mainBody : P[main]?=some (body decode check)
  decodeBody : P[decode]?=some (LightCoefficientDecode.body digit)
  checkBody : P[check]?=some (LightPolynomialProductCheck.body coefficient)
  coefficientBody : P[coefficient]?=some (LightPolynomialCoefficient.reducedBody raw digit)
  rawBody : P[raw]?=some LightPolynomialCoefficient.body
  digitBody : P[digit]?=some (LightRadixDigit.body divide)
  divideBody : P[divide]?=some LightSmallDivide.body

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem Procs.meets {main d e p u v powers target hBase gBase : ℕ}
    (S : Procs P main) (μ : ℕ → ℤ) (f : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word) (hd : depth+3< lim.depth)
    (hp : 1< p) (he : 0< e) (hed : e< d)
    (hpow : powers+(2*d+1)≤ hBase) (htarget : target+2*d≤ hBase)
    (hh : hBase+2*d≤ gBase) (hspace : gBase+2*d≤ lim.space)
    (hpowRead : ∀ i≤2*d, μ (powers+i)=((p^i : ℕ) : ℤ))
    (hfRead : ∀ i <2*d, μ (target+i)=(f i : ℤ))
    (hword : (word d e p u v : ℤ)≤ lim.word) :
    Meets lim P main depth [u,v,p,d,e,powers,target,hBase,gBase] μ (time d e p u v)
      (fun z ν => z=LightPolynomialProductCheck.flag p (digits p u) (digits p v) f
          (e+1) (d-e+1) (2*d) ∧ Kept μ ν hBase) := by
  have hwU : (LightCoefficientDecode.word (2*d) p u 0 1 : ℤ)≤ lim.word := by unfold word at hword; omega
  have hwV : (LightCoefficientDecode.word (2*d) p v 0 1 : ℤ)≤ lim.word := by unfold word at hword; omega
  have hwCheck : ((20*((e+2)*(p+1)^2+2*d+(d-e+1)+10) : ℕ) : ℤ)≤ lim.word := by unfold word at hword; omega
  have hu : (u : ℤ)≤ lim.word := by unfold LightCoefficientDecode.word at hwU; omega
  have hv : (v : ℤ)≤ lim.word := by unfold LightCoefficientDecode.word at hwV; omega
  have hpWord : (p : ℤ)≤ lim.word := by unfold LightCoefficientDecode.word at hwU; omega
  have hdWord : (d : ℤ)≤ lim.word := by unfold LightCoefficientDecode.word at hwU; omega
  have h2d : (2*(d : ℤ))≤ lim.word := by unfold LightCoefficientDecode.word at hwU; omega
  have heWord : (e : ℤ)≤ lim.word := by omega
  have hegWord : ((d-e+1 : ℕ) : ℤ)≤ lim.word := by omega
  have he1Word : ((e+1 : ℕ) : ℤ)≤ lim.word := by omega
  have htwo : (2 : ℤ)≤ lim.word := by unfold word at hword; omega
  have hsub : (d : ℤ)-(e : ℤ)=((d-e : ℕ) : ℤ) := (Int.natCast_sub (by omega)).symm
  apply Meets.of_body S.mainBody
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2*d : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightCoefficientDecode.time, LightPolynomialProductCheck.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightCoefficientDecode.time, LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightCoefficientDecode.time, LightPolynomialProductCheck.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightCoefficientDecode.meets (d := depth+1) (W := 2*d) (p := p) (k := u) (powers := powers) (start := 0) (stride := 1) (dst := hBase) (n := 2*d) S.decodeBody S.digitBody S.divideBody hw (by omega) (by omega) (by omega) (by omega) (Or.inl hpow) hwU (by intro i hi; omega) hpowRead) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightCoefficientDecode.meets (d := depth+1) (W := 2*d) (p := p) (k := u) (powers := powers) (start := 0) (stride := 1) (dst := hBase) (n := 2*d) S.decodeBody S.digitBody S.divideBody hw (by omega) (by omega) (by omega) (by omega) (Or.inl hpow) hwU (by intro i hi; omega) hpowRead) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightCoefficientDecode.time, LightPolynomialProductCheck.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightCoefficientDecode.time, LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightCoefficientDecode.time, LightPolynomialProductCheck.time] <;> omega)
      on_goal -1 => (rintro z₁ μ₁ ⟨uValues,keep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have pow₁ (i : ℕ) (hi : i≤2*d) : μ₁ (powers+i)=((p^i : ℕ) : ℤ) :=
    (keep₁ _ (Or.inl (by omega))).trans (hpowRead i hi)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightCoefficientDecode.meets (d := depth+1) (W := 2*d) (p := p) (k := v) (powers := powers) (start := 0) (stride := 1) (dst := gBase) (n := 2*d) S.decodeBody S.digitBody S.divideBody hw (by omega) (by omega) hspace (by omega) (Or.inl (by omega)) hwV (by intro i hi; omega) pow₁) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightCoefficientDecode.meets (d := depth+1) (W := 2*d) (p := p) (k := v) (powers := powers) (start := 0) (stride := 1) (dst := gBase) (n := 2*d) S.decodeBody S.digitBody S.divideBody hw (by omega) (by omega) hspace (by omega) (Or.inl (by omega)) hwV (by intro i hi; omega) pow₁) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightCoefficientDecode.time, LightPolynomialProductCheck.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightCoefficientDecode.time, LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightCoefficientDecode.time, LightPolynomialProductCheck.time] <;> omega)
      on_goal -1 => (rintro z₂ μ₂ ⟨vValues,keep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have u₂ (i : ℕ) (hi : i< e+1) : μ₂ (hBase+i)=(digits p u i : ℤ) := by
    rw [keep₂ _ (Or.inl (by omega))]
    simpa [digits] using uValues i (by omega)
  have v₂ (i : ℕ) (hi : i< d-e+1) : μ₂ (gBase+i)=(digits p v i : ℤ) := by
    simpa [digits] using vValues i (by omega)
  have f₂ (i : ℕ) (hi : i<2*d) : μ₂ (target+i)=(f i : ℤ) := by
    rw [keep₂ _ (Or.inl (by omega)),keep₁ _ (Or.inl (by omega)),hfRead i hi]
  have digBound (code i : ℕ) : digits p code i< p := Nat.mod_lt _ (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightPolynomialProductCheck.meets (depth := depth+1) S.checkBody S.coefficientBody S.rawBody S.digitBody S.divideBody μ₂ (digits p u) (digits p v) f hw (by omega) (by omega) (by omega) (by omega) u₂ v₂ f₂ (fun i _ => digBound u i) (fun i _ => digBound v i) hwCheck) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightPolynomialProductCheck.meets (depth := depth+1) S.checkBody S.coefficientBody S.rawBody S.digitBody S.divideBody μ₂ (digits p u) (digits p v) f hw (by omega) (by omega) (by omega) (by omega) u₂ v₂ f₂ (fun i _ => digBound u i) (fun i _ => digBound v i) hwCheck) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsub, LightCoefficientDecode.time, LightPolynomialProductCheck.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsub, LightCoefficientDecode.time, LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsub, LightCoefficientDecode.time, LightPolynomialProductCheck.time] <;> omega)
      on_goal -1 => (rintro z ν ⟨hz,hν⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν
  refine ⟨hz,?_⟩
  intro i hi
  change μ₂ i=μ i
  rw [keep₂ _ (Or.inl (by omega)),keep₁ _ (Or.inl hi)]

end ThreeSum.LightExtensionFactorCheck
end

section
/-! unit: Submission.ThreeSum.LightExtensionFactorPredicate (from Submission/Submission/ThreeSum/LightExtensionFactorPredicate.lean) -/

namespace ThreeSum.LightExtensionFactorPredicate
open Light
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
noncomputable local instance (Q : Prop) : Decidable Q := Classical.propDecidable Q

structure Layout where
  p : ℕ
  dim : ℕ
  degree : ℕ
  powers : ℕ
  target : ℕ
  left : ℕ
  right : ℕ

def header (C : Layout) : List ℤ := [C.p,C.dim,C.degree,C.powers,C.target,C.left,C.right]
def get (i : ℕ) : Expr := M ((Expr.op Op.add (v 2 ) ( k i)))

def body (pCore : ℕ) : Stmt :=
  (Stmt.seq (
  .set 3 (M ((Expr.op Op.add (get 3 ) ( get 2)))) ) (Stmt.seq (
  .set 4 (M ((Expr.op Op.add (get 3 ) ( (Expr.op Op.sub (get 1 ) ( get 2)))))) ) (
  .ite ((Cond.lt (v 0 ) ( v 3)))
    (.ite ((Cond.lt (v 1 ) ( v 4)))
      (.call pCore [(Expr.op Op.add (v 0 ) ( v 3)),(Expr.op Op.add (v 1 ) ( v 4)),get 0,get 1,get 2,get 3,get 4,get 5,get 6] 0)
      (.set 0 (k 0)))
    (.set 0 (k 0))
)))

noncomputable def result (C : Layout) (f : ℕ → ℕ) (u v : ℕ) : ℤ :=
  if u< C.p^C.degree ∧ v< C.p^(C.dim-C.degree) then
    LightPolynomialProductCheck.flag C.p
      (LightExtensionFactorCheck.digits C.p (u+C.p^C.degree))
      (LightExtensionFactorCheck.digits C.p (v+C.p^(C.dim-C.degree))) f
      (C.degree+1) (C.dim-C.degree+1) (2*C.dim)
  else 0

def time (C : Layout) (u v : ℕ) : ℕ :=
  LightExtensionFactorCheck.time C.dim C.degree C.p (u+C.p^C.degree) (v+C.p^(C.dim-C.degree))+200

def word (C : Layout) (u v : ℕ) : ℕ :=
  LightExtensionFactorCheck.word C.dim C.degree C.p (u+C.p^C.degree) (v+C.p^(C.dim-C.degree))+100

theorem time_mono (C : Layout) {u v U V : ℕ} (hu : u≤ U) (hv : v≤ V) :
    time C u v≤ time C U V := by
  unfold time LightExtensionFactorCheck.time LightCoefficientDecode.time LightRadixDigit.time
  gcongr

theorem word_mono (C : Layout) {u v U V : ℕ} (hu : u≤ U) (hv : v≤ V) :
    word C u v≤ word C U V := by
  unfold word LightExtensionFactorCheck.word LightCoefficientDecode.word
  omega

structure Procs (P : Program) (main : ℕ) where
  core : ℕ
  mainBody : P[main]?=some (body core)
  coreProcs : LightExtensionFactorCheck.Procs P core

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem Procs.meets {main ctx u v : ℕ} (S : Procs P main) (C : Layout) (μ : ℕ → ℤ) (f : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word) (hd : depth+4< lim.depth)
    (hp : 1< C.p) (he : 0< C.degree) (hed : C.degree< C.dim)
    (H : Seg μ ctx (header C)) (hctx : ctx+7≤ C.left)
    (hpow : C.powers+(2*C.dim+1)≤ C.left)
    (htarget : C.target+2*C.dim≤ C.left) (hleft : C.left+2*C.dim≤ C.right)
    (hspace : C.right+2*C.dim≤ lim.space)
    (hpowRead : ∀ i≤2*C.dim, μ (C.powers+i)=((C.p^i : ℕ) : ℤ))
    (hfRead : ∀ i <2*C.dim, μ (C.target+i)=(f i : ℤ))
    (hword : (word C u v : ℤ)≤ lim.word) :
    Meets lim P main depth [u,v,ctx] μ (time C u v)
      (fun z ν => z=result C f u v ∧ Kept μ ν C.left) := by
  have h0 := H 0 (by simp [header])
  have h1 := H 1 (by simp [header])
  have h2 := H 2 (by simp [header])
  have h3 := H 3 (by simp [header])
  have h4 := H 4 (by simp [header])
  have h5 := H 5 (by simp [header])
  have h6 := H 6 (by simp [header])
  simp only [header,List.getElem_cons_zero,List.getElem_cons_succ,Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6
  have ha0 : ((ctx : ℤ)+0).toNat=ctx+0 := by omega
  have ha1 : ((ctx : ℤ)+1).toNat=ctx+1 := by omega
  have ha2 : ((ctx : ℤ)+2).toNat=ctx+2 := by omega
  have ha3 : ((ctx : ℤ)+3).toNat=ctx+3 := by omega
  have ha4 : ((ctx : ℤ)+4).toNat=ctx+4 := by omega
  have ha5 : ((ctx : ℤ)+5).toNat=ctx+5 := by omega
  have ha6 : ((ctx : ℤ)+6).toNat=ctx+6 := by omega
  have hpeAddr : ((C.powers : ℤ)+(C.degree : ℤ)).toNat=C.powers+C.degree := by omega
  have hpgAddr : ((C.powers : ℤ)+(C.dim : ℤ)-(C.degree : ℤ)).toNat=C.powers+(C.dim-C.degree) := by omega
  have hpgAddr2 : ((C.powers : ℤ)+((C.dim : ℤ)-(C.degree : ℤ))).toNat=C.powers+(C.dim-C.degree) := by omega
  have hpe := hpowRead C.degree (by omega)
  have hpg := hpowRead (C.dim-C.degree) (by omega)
  have hwCore : (LightExtensionFactorCheck.word C.dim C.degree C.p (u+C.p^C.degree)
      (v+C.p^(C.dim-C.degree)) : ℤ)≤ lim.word := by unfold word at hword; omega
  have hpowMax : ((C.p^(2*C.dim+1) : ℕ) : ℤ)≤ lim.word := by
    unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore
    omega
  have hpeWord : ((C.p^C.degree : ℕ) : ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))).trans hpowMax
  have hpgWord : ((C.p^(C.dim-C.degree) : ℕ) : ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) (by omega))).trans hpowMax
  have huWord : (u : ℤ)≤ lim.word := by unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore; omega
  have hvWord : (v : ℤ)≤ lim.word := by unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore; omega
  have hpWord : (C.p : ℤ)≤ lim.word := by unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore; omega
  have hupWord : ((u+C.p^C.degree : ℕ) : ℤ)≤ lim.word := by unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore; omega
  have hvpWord : ((v+C.p^(C.dim-C.degree) : ℕ) : ℤ)≤ lim.word := by unfold LightExtensionFactorCheck.word LightCoefficientDecode.word at hwCore; omega
  have hupInt : (u : ℤ)+(C.p : ℤ)^C.degree≤ lim.word := by exact_mod_cast hupWord
  have hvpInt : (v : ℤ)+(C.p : ℤ)^(C.dim-C.degree)≤ lim.word := by exact_mod_cast hvpWord
  have hpeIntNonneg : 0≤(C.p : ℤ)^C.degree := by positivity
  have hpgIntNonneg : 0≤(C.p : ℤ)^(C.dim-C.degree) := by positivity
  apply Meets.of_body S.mainBody
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (C.p^C.degree : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get, h0, h1, h2, h3, ha0, ha1, ha2, ha3, hpeAddr, hpe, ]; first | omega | (ring_nf; omega)) | omega | (simp [get, h0, h1, h2, h3, ha0, ha1, ha2, ha3, hpeAddr, hpe] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, get, h0, h1, h2, h3, ha0, ha1, ha2, ha3, hpeAddr, hpe] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (C.p^(C.dim-C.degree) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get, h0, h1, h2, h3, ha0, ha1, ha2, ha3, hpgAddr, hpg, ]; first | omega | (ring_nf; omega)) | omega | (simp [get, h0, h1, h2, h3, ha0, ha1, ha2, ha3, hpgAddr, hpg] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, get, h0, h1, h2, h3, ha0, ha1, ha2, ha3, hpgAddr, hpgAddr2, hpg] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.iteLast ?_ ?_ (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get, ]; first | omega | (ring_nf; omega)) | omega | (simp [get] <;> first | omega | (ring_nf; omega))))
  · intro hu
    have hu' : u< C.p^C.degree := by exact_mod_cast (show (u : ℤ)<((C.p^C.degree : ℕ) : ℤ) from hu)
    refine Ends.iteLast ?_ ?_ (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)) (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get, ]; first | omega | (ring_nf; omega)) | omega | (simp [get] <;> first | omega | (ring_nf; omega))))
    · intro hv
      have hv' : v< C.p^(C.dim-C.degree) := by exact_mod_cast (show (v : ℤ)<((C.p^(C.dim-C.degree) : ℕ) : ℤ) from hv)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((S.coreProcs.meets (depth := depth+1) μ f hw (by omega) hp he hed hpow htarget hleft hspace hpowRead hfRead hwCore) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (S.coreProcs.meets (depth := depth+1) μ f hw (by omega) hp he hed hpow htarget hleft hspace hpowRead hfRead hwCore) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get, hupInt, hvpInt, h0, h1, h2, h3, h4, h5, h6, ha0, ha1, ha2, ha3, ha4, ha5, ha6, LightExtensionFactorCheck.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [get, hupInt, hvpInt, h0, h1, h2, h3, h4, h5, h6, ha0, ha1, ha2, ha3, ha4, ha5, ha6, LightExtensionFactorCheck.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, get, hupInt, hvpInt, h0, h1, h2, h3, h4, h5, h6, ha0, ha1, ha2, ha3, ha4, ha5, ha6, LightExtensionFactorCheck.time] <;> omega)
      on_goal -1 => (rintro z ν ⟨hz,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
      exact ⟨by simpa [result,hu',hv'] using hz,hkeep⟩
    · intro hv
      have hv' : ¬v< C.p^(C.dim-C.degree) := by exact_mod_cast (show ¬(v : ℤ)<((C.p^(C.dim-C.degree) : ℕ) : ℤ) from hv)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get, ]; first | omega | (ring_nf; omega)) | omega | (simp [get] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, get] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [result,hv'],SameOn.refl⟩
  · intro hu
    have hu' : ¬u< C.p^C.degree := by exact_mod_cast (show ¬(u : ℤ)<((C.p^C.degree : ℕ) : ℤ) from hu)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get, ]; first | omega | (ring_nf; omega)) | omega | (simp [get] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, get] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [result,hu'],SameOn.refl⟩

def program : Program :=
  [body 1,LightExtensionFactorCheck.body 2 5,LightCoefficientDecode.body 3,
    LightRadixDigit.body 4,LightSmallDivide.body,LightPolynomialProductCheck.body 6,
    LightPolynomialCoefficient.reducedBody 7 3,LightPolynomialCoefficient.body]

def procs : Procs program 0 where
  core := 1
  mainBody := rfl
  coreProcs := {
    decode := 2, check := 5, digit := 3, divide := 4, coefficient := 6, raw := 7,
    mainBody := rfl,decodeBody := rfl,checkBody := rfl,coefficientBody := rfl,
    rawBody := rfl,digitBody := rfl,divideBody := rfl }

end ThreeSum.LightExtensionFactorPredicate
end

section
/-! unit: Submission.ThreeSum.PairFirst (from Submission/Submission/ThreeSum/PairFirst.lean) -/
namespace ThreeSum.LightPairSearch
def first (good : ℕ → Prop) [DecidablePred good] : ℕ → ℕ
  | 0 => 0
  | k+1 => if first good k=0 ∧ good k then k+1 else first good k

theorem first_le (good : ℕ → Prop) [DecidablePred good] : ∀ k, first good k≤ k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [first]; split <;> omega

theorem first_spec (good : ℕ → Prop) [DecidablePred good] : ∀ k,
    (first good k=0 ↔ ∀ i < k, ¬good i) ∧
    (∀ s, first good k=s+1 → s< k ∧ good s ∧ ∀ i < s, ¬good i) := by
  intro k
  induction k with
  | zero => simp [first]
  | succ k ih =>
    by_cases hz : first good k=0
    · by_cases hg : good k
      · simp only [first,hz,hg,and_self,ite_true]
        constructor
        · constructor
          · omega
          · intro h; exact False.elim ((h k (by omega)) hg)
        · intro s hs
          have he : s=k := by omega
          subst s
          exact ⟨by omega,hg,ih.1.mp hz⟩
      · simp only [first,hz,hg,and_false,ite_false]
        constructor
        · simp only [true_iff]
          intro i hi
          by_cases hik : i< k
          · exact ih.1.mp hz i hik
          · have he : i=k := by omega
            simpa only [he] using hg
        · intro s hs; omega
    · simp only [first,hz,false_and,ite_false]
      constructor
      · constructor
        · exact fun h => False.elim h
        · intro h; exact False.elim (hz (ih.1.mpr (fun i hi => h i (by omega))))
      · intro s hs
        obtain ⟨hlt,hgood,hmin⟩ := ih.2 s hs
        exact ⟨by omega,hgood,hmin⟩

def goodCode (q : ℕ) (good : ℕ → ℕ → Prop) (k : ℕ) : Prop := good (k/q) (k%q)
instance (q : ℕ) (good : ℕ → ℕ → Prop) [DecidableRel good] : DecidablePred (goodCode q good) :=
  fun k => inferInstanceAs (Decidable (good (k/q) (k%q)))

theorem goodCode_pair (q u v : ℕ) (hq : 0< q) (hv : v< q)
    (good : ℕ → ℕ → Prop) : goodCode q good (u*q+v) ↔ good u v := by
  have hdiv : (u*q+v)/q=u := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hq,Nat.div_eq_of_lt hv,Nat.zero_add]
  have hmod : (u*q+v)%q=v := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hv]
  simp only [goodCode,hdiv,hmod]


end ThreeSum.LightPairSearch
end

section
/-! unit: Submission.ThreeSum.LightPairSearch (from Submission/Submission/ThreeSum/LightPairSearch.lean) -/

namespace ThreeSum.LightPairSearch
open Light
set_option maxRecDepth 18000

def rowBody (pPred : ℕ) : Stmt :=
  (Stmt.seq (
  .for 4 (v 0)
    (.ite ((Cond.eq (v 3 ) ( k 0)))
      ((Stmt.seq (.call pPred [v 1,v 4,v 2] 5 ) (
        .ite ((Cond.lt (k 0 ) ( v 5))) (.set 3 ((Expr.op Op.add (Expr.op Op.add (k 1 ) ( (Expr.op Op.mul (v 1 ) ( v 0)) )) ( v 4)))) .skip)))
      .skip) ) (
  .set 0 (v 3)
))

def rowTime (q T : ℕ) : ℕ := q*(T+100)+20

def RowInv (I : (ℕ → ℤ) → Prop) (q u ctx : ℕ)
    (good : ℕ → ℕ → Prop) [DecidableRel good] (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [q,u,ctx,first (goodCode q good) (u*q+j),j,r],ν⟩ ∧ I ν

variable {lim : Limits} {P : Program}

theorem row_meets {pRow pPred q u ctx T d : ℕ}
    (hrow : P[pRow]?=some (rowBody pPred))
    (good : ℕ → ℕ → Prop) [DecidableRel good] (I : (ℕ → ℤ) → Prop)
    (hq : 0< q) (hu : u< q) (μ : ℕ → ℤ) (hI : I μ)
    (hword : ((q*q+q+ctx+20 : ℕ) : ℤ) ≤ lim.word)
    (hd : d< lim.depth)
    (hpred : ∀ v < q, ∀ ν, I ν → Meets lim P pPred (d+1) [u,v,ctx] ν T
      (fun r ξ => r=(if good u v then 1 else 0) ∧ I ξ)) :
    Meets lim P pRow d [q,u,ctx,first (goodCode q good) (u*q)] μ (rowTime q T)
      (fun r ν => r=(first (goodCode q good) ((u+1)*q) : ℤ) ∧ I ν) := by
  have hqW : (q : ℤ) ≤ lim.word := by omega
  have huW : (u : ℤ) ≤ lim.word := by omega
  have hctxW : (ctx : ℤ) ≤ lim.word := by omega
  have hcode (j : ℕ) (hj : j≤ q) : u*q+j≤ q*q := by
    have hh := Nat.mul_le_mul_right q (show u+1≤ q by omega)
    nlinarith
  apply Meets.of_body hrow
  unfold rowBody rowTime
  refine Ends.pieceThen (Ends.for (T := q*(T+100)+10)
    (Q := RowInv I q u ctx good q) (RowInv I q u ctx good) q (T+80)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  · refine ⟨0,μ,?_,hI⟩
    simp only [Nat.add_zero,update_frame_setLocal]
    exact congrArg (fun loc => (⟨loc,μ⟩ : State)) (frame_append_zeros _ 1).symm
  · rintro j _ hj _ ⟨rval,ν,rfl,hν⟩
    have hprefix := first_le (goodCode q good) (u*q+j)
    have hprefixNext := first_le (goodCode q good) (u*q+(j+1))
    have hjW : (j : ℤ) ≤ lim.word := by omega
    have hsmall := hcode j (by omega)
    have hsmallNext := hcode (j+1) (by omega)
    have hprod : ((u*q : ℕ) : ℤ) ≤ lim.word := by omega
    have hcodeW : ((u*q+j+1 : ℕ) : ℤ) ≤ lim.word := by omega
    have hprefW : ((first (goodCode q good) (u*q+j) : ℕ) : ℤ) ≤ lim.word := by omega
    have hgood := goodCode_pair q u j hq hj good
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (first (goodCode q good) (u*q+j)=0) (fun hz => ?_) (fun hnz => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hpred j hj ν hν) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hpred j hj ν hν) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ξ ⟨hr,hξ⟩; try with_unfolding_none refine Ends.skip ?_))
      by_cases hg : good u j
      · have hr' : result=1 := by simpa only [hg,ite_true] using hr
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ)< result) (fun hpos => ?_) (fun hnonpos => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr', ]; first | omega | (ring_nf; omega)) | omega | (simp [hr'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr'] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
        · (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (u*q+j+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_assoc, ]; first | omega | (ring_nf; omega)) | omega | (simp [Nat.add_assoc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, Nat.add_assoc] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
          refine ⟨by simp,1,ξ,?_,hξ⟩
          have hgc := hgood.mpr hg
          simp [first,hz,hgc,update_frame_setLocal,Nat.add_assoc,hr']
        · omega
      · have hr' : result=0 := by simpa only [hg,ite_false] using hr
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ)< result) (fun hpos => ?_) (fun hnonpos => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr', ]; first | omega | (ring_nf; omega)) | omega | (simp [hr'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr'] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
        · omega
        · apply Ends.skip
          refine ⟨by simp,0,ξ,?_,hξ⟩
          have hgc : ¬goodCode q good (u*q+j) := by simpa only [hgood] using hg
          simp [first,hz,hgc,update_frame_setLocal,Nat.add_assoc,hr']
    · apply Ends.skip
      refine ⟨by simp,rval,ν,?_,hν⟩
      simp [first,hnz,update_frame_setLocal,Nat.add_assoc]
  · intro σ _ hshape; exact hshape
  · rintro j _ hj _ ⟨rval,ν,rfl,hν⟩; simp
  · rintro σ ⟨rval,ν,rfl,hν⟩
    have hb := first_le (goodCode q good) (u*q+q)
    have hsmall := hcode q le_rfl
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (first (goodCode q good) ((u+1)*q) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_mul, Nat.one_mul, ]; first | omega | (ring_nf; omega)) | omega | (simp [Nat.add_mul, Nat.one_mul] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, Nat.add_mul, Nat.one_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,hν⟩

end ThreeSum.LightPairSearch
end

section
/-! unit: Submission.ThreeSum.LightPairSearchMain (from Submission/Submission/ThreeSum/LightPairSearchMain.lean) -/

namespace ThreeSum.LightPairSearch
open Light
set_option maxRecDepth 18000

def body (pRow : ℕ) : Stmt :=
  (Stmt.seq (
  .set 2 (k 0) ) (Stmt.seq (
  .for 3 (v 0) (.call pRow [v 0,v 3,v 1,v 2] 2) ) (
  .set 0 (v 2)
)))

def time (q T : ℕ) : ℕ := q*(rowTime q T+60)+20

def Inv (I : (ℕ → ℤ) → Prop) (q ctx : ℕ)
    (good : ℕ → ℕ → Prop) [DecidableRel good] (i : ℕ) (σ : State) : Prop :=
  ∃ ν : ℕ → ℤ, σ=⟨frame [q,ctx,first (goodCode q good) (i*q),i],ν⟩ ∧ I ν

variable {lim : Limits} {P : Program}

theorem meets {pMain pRow pPred q ctx T d : ℕ}
    (hmain : P[pMain]?=some (body pRow)) (hrow : P[pRow]?=some (rowBody pPred))
    (good : ℕ → ℕ → Prop) [DecidableRel good] (I : (ℕ → ℤ) → Prop)
    (hq : 0< q) (μ : ℕ → ℤ) (hI : I μ)
    (hword : ((q*q+q+ctx+20 : ℕ) : ℤ) ≤ lim.word)
    (hd : d+1< lim.depth)
    (hpred : ∀ u < q, ∀ v < q, ∀ ν, I ν → Meets lim P pPred (d+2) [u,v,ctx] ν T
      (fun r ξ => r=(if good u v then 1 else 0) ∧ I ξ)) :
    Meets lim P pMain d [q,ctx] μ (time q T)
      (fun r ν => r=(first (goodCode q good) (q*q) : ℤ) ∧ I ν) := by
  have hqW : (q : ℤ)≤ lim.word := by omega
  have hctxW : (ctx : ℤ)≤ lim.word := by omega
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [rowTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rowTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := q*(rowTime q T+60)+10)
    (Q := Inv I q ctx good q) (Inv I q ctx good) q (rowTime q T+40)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  · exact ⟨μ,by simp [Inv,first,update_frame_setLocal],hI⟩
  · rintro i _ hi _ ⟨ν,rfl,hν⟩
    have hcode : i*q≤ q*q := Nat.mul_le_mul_right q (by omega)
    have hpref := first_le (goodCode q good) (i*q)
    have hiW : (i : ℤ)≤ lim.word := by omega
    have hcall := row_meets (d := d+1) hrow good I hq hi ν hν hword (by omega)
      (fun v hv ξ hξ => hpred i hi v hv ξ hξ)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ξ ⟨hr,hξ⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,ξ,?_,hξ⟩
    simp [setLocal,hr,update_frame_setLocal]
  · intro σ _ hshape; exact hshape
  · rintro i _ hi _ ⟨ν,rfl,hν⟩; simp
  · rintro σ ⟨ν,rfl,hν⟩
    have hpref := first_le (goodCode q good) (q*q)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (first (goodCode q good) (q*q) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,hν⟩

theorem time_bound (q T : ℕ) (hq : 0< q) : time q T≤ q*q*(T+200)+100 := by
  have hsq : q≤ q*q := by nlinarith
  unfold time rowTime
  nlinarith

/-- Correctness of the finite exhaustive search, including its no-hit case. -/
theorem first_pair_spec (q : ℕ) (hq : 0< q) (good : ℕ → ℕ → Prop) [DecidableRel good] :
    (first (goodCode q good) (q*q)=0 ↔ ∀ u < q, ∀ v < q, ¬good u v) ∧
    (∀ code, first (goodCode q good) (q*q)=code+1 →
      code/q< q ∧ code%q< q ∧ good (code/q) (code%q) ∧
      ∀ u < q, ∀ v < q, u*q+v< code → ¬good u v) := by
  have hs := first_spec (goodCode q good) (q*q)
  constructor
  · rw [hs.1]
    constructor
    · intro h u hu v hv
      have ht : u*q+v< q*q := by
        have hh := Nat.mul_le_mul_right q (show u+1≤ q by omega)
        nlinarith
      exact fun hg => h _ ht ((goodCode_pair q u v hq hv good).mpr hg)
    · intro h code hc
      exact h _ ((Nat.div_lt_iff_lt_mul hq).mpr hc) _ (Nat.mod_lt _ hq)
  · intro code hc
    obtain ⟨hcode,hgood,hmin⟩ := hs.2 code hc
    refine ⟨(Nat.div_lt_iff_lt_mul hq).mpr hcode,Nat.mod_lt _ hq,hgood,?_⟩
    intro u hu v hv hlt hg
    exact hmin _ hlt ((goodCode_pair q u v hq hv good).mpr hg)

end ThreeSum.LightPairSearch
end

section
/-! unit: Submission.ThreeSum.LightPairSearchProgram (from Submission/Submission/ThreeSum/LightPairSearchProgram.lean) -/

namespace ThreeSum.LightPairSearch
open Light
variable {lim : Limits}

def program (predicates : Program) (pPred : ℕ) : Program :=
  predicates++[rowBody pPred,body predicates.length]

/-- The arbitrary predicate library is physically included in the program.
Every call uses its proved execution time and preserves its memory invariant. -/
theorem program_meets (predicates : Program) (pPred : ℕ) {q ctx T d : ℕ}
    (good : ℕ → ℕ → Prop) [DecidableRel good] (I : (ℕ → ℤ) → Prop)
    (hq : 0< q) (μ : ℕ → ℤ) (hI : I μ)
    (hword : ((q*q+q+ctx+20 : ℕ) : ℤ) ≤ lim.word)
    (hd : d+1< lim.depth)
    (hpred : ∀ u < q, ∀ v < q, ∀ ν, I ν → Meets lim predicates pPred (d+2) [u,v,ctx] ν T
      (fun r ξ => r=(if good u v then 1 else 0) ∧ I ξ)) :
    Meets lim (program predicates pPred) (predicates.length+1) d [q,ctx] μ
      (q*q*(T+200)+100)
      (fun r ν => r=(first (goodCode q good) (q*q) : ℤ) ∧ I ν) := by
  have hmain : (program predicates pPred)[predicates.length+1]?=some (body predicates.length) := by
    simp [program,List.getElem?_append_right]
  have hrow : (program predicates pPred)[predicates.length]?=some (rowBody pPred) := by
    simp [program,List.getElem?_append_right]
  have hc := meets hmain hrow good I hq μ hI hword hd
    (fun u hu v hv ν hν => (hpred u hu v hv ν hν).append [rowBody pPred,body predicates.length])
  exact hc.mono_time (time_bound q T hq)

end ThreeSum.LightPairSearch
end

section
/-! unit: Submission.ThreeSum.LightExtensionFactorSearch (from Submission/Submission/ThreeSum/LightExtensionFactorSearch.lean) -/

noncomputable section
namespace ThreeSum.LightExtensionFactorSearch
open Light LightExtensionFactorPredicate
variable {lim : Limits}
noncomputable local instance (Q : Prop) : Decidable Q := Classical.propDecidable Q

def good (C : Layout) (f : ℕ → ℕ) (u v : ℕ) : Prop :=
  u< C.p^C.degree ∧ v< C.p^(C.dim-C.degree) ∧
    LightPolynomialProductCheck.Valid C.p
      (LightExtensionFactorCheck.digits C.p (u+C.p^C.degree))
      (LightExtensionFactorCheck.digits C.p (v+C.p^(C.dim-C.degree))) f
      (C.degree+1) (C.dim-C.degree+1) (2*C.dim)

theorem result_flag (C : Layout) (f : ℕ → ℕ) (u v : ℕ) :
    result C f u v=(if good C f u v then 1 else 0) := by
  by_cases hu : u< C.p^C.degree
  · by_cases hv : v< C.p^(C.dim-C.degree)
    · by_cases hval : LightPolynomialProductCheck.Valid C.p
        (LightExtensionFactorCheck.digits C.p (u+C.p^C.degree))
        (LightExtensionFactorCheck.digits C.p (v+C.p^(C.dim-C.degree))) f
        (C.degree+1) (C.dim-C.degree+1) (2*C.dim)
      · simp [result,LightPolynomialProductCheck.flag,good,hu,hv,hval]
      · simp [result,LightPolynomialProductCheck.flag,good,hu,hv,hval]
    · simp [result,good,hu,hv]
  · simp [result,good,hu]

def program : Program := LightPairSearch.program LightExtensionFactorPredicate.program 0

/-- Ten actual procedures search all properly bounded monic factor codes.
The exhaustive loops include coefficient decoding and product checks. -/
theorem program_meets (C : Layout) {ctx q depth : ℕ} (μ : ℕ → ℤ) (f : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word) (hd : depth+6< lim.depth)
    (hq : 0< q) (hp : 1< C.p) (he : 0< C.degree) (hed : C.degree< C.dim)
    (H : Seg μ ctx (header C)) (hctx : ctx+7≤ C.left)
    (hpow : C.powers+(2*C.dim+1)≤ C.left)
    (htarget : C.target+2*C.dim≤ C.left) (hleft : C.left+2*C.dim≤ C.right)
    (hspace : C.right+2*C.dim≤ lim.space)
    (hpowRead : ∀ i≤2*C.dim, μ (C.powers+i)=((C.p^i : ℕ) : ℤ))
    (hfRead : ∀ i <2*C.dim, μ (C.target+i)=(f i : ℤ))
    (hword : (word C q q : ℤ)≤ lim.word)
    (hsearchWord : ((q*q+q+ctx+20 : ℕ) : ℤ)≤ lim.word) :
    Meets lim program 9 depth [q,ctx] μ
      (q*q*(time C q q+200)+100)
      (fun r ν => r=(LightPairSearch.first (LightPairSearch.goodCode q (good C f)) (q*q) : ℤ) ∧
        Kept μ ν C.left) := by
  let I := fun ν : ℕ → ℤ => Kept μ ν C.left
  apply LightPairSearch.program_meets LightExtensionFactorPredicate.program 0
    (good C f) I hq μ (fun _ _ => rfl) hsearchWord (by omega)
  intro u hu v hv ν hν
  have Hν : Seg ν ctx (header C) := by
    intro i hi
    have hi' : i<7 := by simpa [header] using hi
    exact (hν _ (by omega)).trans (H i hi)
  have hpowν (i : ℕ) (hi : i≤2*C.dim) : ν (C.powers+i)=((C.p^i : ℕ) : ℤ) :=
    (hν _ (by omega)).trans (hpowRead i hi)
  have hfν (i : ℕ) (hi : i<2*C.dim) : ν (C.target+i)=(f i : ℤ) :=
    (hν _ (by omega)).trans (hfRead i hi)
  have hwuv : (word C u v : ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr (word_mono C hu.le hv.le)).trans hword
  have hc := LightExtensionFactorPredicate.procs.meets (depth := depth+2) C ν f hw (by omega)
    hp he hed Hν hctx hpow htarget hleft hspace hpowν hfν hwuv
  apply hc.mono (time_mono C hu.le hv.le)
  rintro r ξ ⟨hr,hkeep⟩
  refine ⟨hr.trans (result_flag C f u v),?_⟩
  intro a ha
  exact (hkeep a ha).trans (hν a ha)

/-- With a code range covering all bounded coefficient vectors, no hit
means no proper monic factor pair at this degree, with no residual code cutoff. -/
theorem nohit_all (C : Layout) (f : ℕ → ℕ) (q : ℕ) (hq : 0< q)
    (hp : 1≤ C.p) (he : C.degree≤ C.dim) (hcodes : C.p^C.dim≤ q) :
    LightPairSearch.first (LightPairSearch.goodCode q (good C f)) (q*q)=0 ↔
      ∀ u v, ¬good C f u v := by
  rw [(LightPairSearch.first_pair_spec q hq (good C f)).1]
  constructor
  · intro h u v hg
    have hu : u< q := hg.1.trans_le ((Nat.pow_le_pow_right hp he).trans hcodes)
    have hv : v< q := hg.2.1.trans_le ((Nat.pow_le_pow_right hp (Nat.sub_le _ _)).trans hcodes)
    exact h u hu v hv hg
  · intro h u hu v hv
    exact h u v

end ThreeSum.LightExtensionFactorSearch
end

section
/-! unit: Submission.ThreeSum.TernaryExtensionEncoding (from Submission/Submission/ThreeSum/TernaryExtensionEncoding.lean) -/

/-!
# Finite extension representation for the original-vector row menu

Existence of an irreducible polynomial justifies a finite exhaustive search.
The representation used after that search is its genuine monomial basis,
not an input-dependent table of field operations.
-/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding

open Polynomial


variable (p : ℕ) [Fact p.Prime]

theorem exists_monic_irreducible (d : ℕ) (hd : 0< d) :
    ∃ f : (ZMod p)[X], f.Monic ∧ Irreducible f ∧ f.natDegree=d := by
  let E := GaloisField p d
  obtain ⟨a,ha⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) E
  have hi : IsIntegral (ZMod p) a := IsIntegral.of_finite (ZMod p) a
  refine ⟨minpoly (ZMod p) a,minpoly.monic hi,minpoly.irreducible hi,?_⟩
  have hn := (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod p) a).mp ha
  exact hn.trans (GaloisField.finrank p (by omega))

variable {p}

def coefficients {f : (ZMod p)[X]} (hf : f.Monic) :
    AdjoinRoot f ≃ₗ[ZMod p] (Fin f.natDegree → ZMod p) :=
  (AdjoinRoot.powerBasisAux' hf).equivFun

def constantCoefficient {f : (ZMod p)[X]} (hf : f.Monic) (hd : 0< f.natDegree) :
    AdjoinRoot f →ₗ[ZMod p] ZMod p :=
  (LinearMap.proj (⟨0,hd⟩ : Fin f.natDegree)).comp (coefficients hf).toLinearMap

theorem constantCoefficient_surjective {f : (ZMod p)[X]} (hf : f.Monic)
    (hd : 0< f.natDegree) : Function.Surjective (constantCoefficient hf hd) := by
  intro a
  refine ⟨(coefficients hf).symm (fun _ => a),?_⟩
  simp [constantCoefficient]

theorem constantCoefficient_ne_zero {f : (ZMod p)[X]} (hf : f.Monic)
    (hd : 0< f.natDegree) : constantCoefficient hf hd≠0 := by
  intro h
  obtain ⟨x,hx⟩ := constantCoefficient_surjective hf hd (1 : ZMod p)
  rw [h,LinearMap.zero_apply] at hx
  exact zero_ne_one hx

theorem extension_card {f : (ZMod p)[X]} (hf : f.Monic) :
    Nat.card (AdjoinRoot f)=p^f.natDegree := by
  rw [Nat.card_congr (coefficients hf).toEquiv]
  simp [Nat.card_fun,Nat.card_zmod]

def encode {f : (ZMod p)[X]} (hf : f.Monic) (x : AdjoinRoot f) : ℕ :=
  Nat.ofDigits p (List.ofFn fun i => ((coefficients hf) x i).val)

theorem encode_lt {f : (ZMod p)[X]} (hf : f.Monic) (x : AdjoinRoot f) :
    encode hf x< p^f.natDegree := by
  have hp : 1< p := (Fact.out : p.Prime).one_lt
  have h := Nat.ofDigits_lt_base_pow_length hp
    (l := List.ofFn fun i => ((coefficients hf) x i).val) (by
      intro n hn
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
      exact ZMod.val_lt _)
  simpa [encode] using h

theorem encode_injective {f : (ZMod p)[X]} (hf : f.Monic) :
    Function.Injective (encode hf) := by
  intro x y hxy
  have hlist : (List.ofFn fun i => ((coefficients hf) x i).val)=
      (List.ofFn fun i => ((coefficients hf) y i).val) := by
    apply Nat.ofDigits_inj_of_len_eq (Fact.out : p.Prime).one_lt (by simp)
    · intro n hn
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
      exact ZMod.val_lt _
    · intro n hn
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
      exact ZMod.val_lt _
    · exact hxy
  apply (coefficients hf).injective
  funext i
  apply ZMod.val_injective
  have he := congrArg (fun l : List ℕ => l[i.val]?) hlist
  simpa using he

theorem ofDigits_ofFn_mod {d : ℕ} (hd : 0< d) (a : Fin d → ℕ) :
    Nat.ofDigits p (List.ofFn a)%p=a ⟨0,hd⟩%p := by
  cases d with
  | zero => omega
  | succ d => simp [List.ofFn_succ,Nat.ofDigits_cons,Nat.add_mod]

theorem encode_mod {f : (ZMod p)[X]} (hf : f.Monic) (hd : 0< f.natDegree)
    (x : AdjoinRoot f) : encode hf x%p=(constantCoefficient hf hd x).val := by
  rw [encode,ofDigits_ofFn_mod hd]
  rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
  rfl

def encodedEquiv {f : (ZMod p)[X]} (hf : f.Monic) :
    AdjoinRoot f ≃ Fin (p^f.natDegree) := by
  letI : Fintype (AdjoinRoot f) := Fintype.ofEquiv
    (Fin f.natDegree → ZMod p) (coefficients hf).toEquiv.symm
  exact Equiv.ofBijective (fun x => ⟨encode hf x,encode_lt hf x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h => encode_injective hf (congrArg Fin.val h),by
        simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using extension_card hf⟩)

end ThreeSum.TernaryExtensionEncoding
end

section
/-! unit: Submission.ThreeSum.TernaryExtensionCandidates (from Submission/Submission/ThreeSum/TernaryExtensionCandidates.lean) -/

/-! Finite monic candidates and explicit polynomial-sized row-menu field. -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding

open Polynomial Finset


variable {p : ℕ} [Fact p.Prime]

def vectorPolynomial {d : ℕ} (a : Fin d → ZMod p) : (ZMod p)[X] :=
  ∑ i : Fin d, monomial i.val (a i)

theorem vectorPolynomial_degree_lt {d : ℕ} (a : Fin d → ZMod p) :
    (vectorPolynomial a).degree < d := by
  unfold vectorPolynomial
  simp_rw [← C_mul_X_pow_eq_monomial]
  exact degree_sum_fin_lt a

theorem vectorPolynomial_coeff {d : ℕ} (a : Fin d → ZMod p) (i : Fin d) :
    (vectorPolynomial a).coeff i.val=a i := by
  simp only [vectorPolynomial,finsetSum_coeff,coeff_monomial,Fin.val_eq_val,
    Finset.sum_ite_eq',if_pos (Finset.mem_univ i)]

def monicCandidate {d : ℕ} (a : Fin d → ZMod p) : (ZMod p)[X] :=
  X^d+vectorPolynomial a

theorem monicCandidate_monic {d : ℕ} (a : Fin d → ZMod p) : (monicCandidate a).Monic := by
  exact monic_X_pow_add (vectorPolynomial_degree_lt a)

theorem monicCandidate_degree {d : ℕ} (a : Fin d → ZMod p) :
    (monicCandidate a).natDegree=d := by
  have h := natDegree_add_eq_left_of_degree_lt
    (p := (X^d : (ZMod p)[X])) (q := vectorPolynomial a)
    (by simpa using vectorPolynomial_degree_lt a)
  simpa only [monicCandidate,natDegree_X_pow] using h

theorem monicCandidate_coeff {d : ℕ} (a : Fin d → ZMod p) (i : Fin d) :
    (monicCandidate a).coeff i.val=a i := by
  rw [monicCandidate,coeff_add,coeff_X_pow,if_neg (by omega),zero_add]
  exact vectorPolynomial_coeff a i

theorem monicCandidate_of_monic {d : ℕ} {f : (ZMod p)[X]}
    (hf : f.Monic) (hd : f.natDegree=d) :
    monicCandidate (fun i : Fin d => f.coeff i.val)=f := by
  ext k
  by_cases hk : k< d
  · simpa using monicCandidate_coeff (fun i : Fin d => f.coeff i.val) ⟨k,hk⟩
  · by_cases he : k=d
    · subst k
      have hc := (monicCandidate_monic (fun i : Fin d => f.coeff i.val)).coeff_natDegree
      rw [monicCandidate_degree] at hc
      rw [hc]
      simpa [hd] using hf.coeff_natDegree.symm
    · have hlt : d< k := by omega
      rw [coeff_eq_zero_of_natDegree_lt (by simpa [monicCandidate_degree] using hlt),
        coeff_eq_zero_of_natDegree_lt (by omega)]

theorem monicCandidate_injective (d : ℕ) :
    Function.Injective (monicCandidate (p := p) (d := d)) := by
  intro a b h
  funext i
  have hc := congrArg (fun f : (ZMod p)[X] => f.coeff i.val) h
  simpa only [monicCandidate_coeff] using hc

theorem exists_irreducible_candidate (d : ℕ) (hd : 0< d) :
    ∃ a : Fin d → ZMod p, Irreducible (monicCandidate a) := by
  obtain ⟨f,hmon,hI,hdeg⟩ := exists_monic_irreducible p d hd
  refine ⟨fun i => f.coeff i.val,?_⟩
  rw [monicCandidate_of_monic hmon hdeg]
  exact hI

theorem monic_candidate_count (d : ℕ) :
    (univ.image (monicCandidate (p := p) (d := d))).card=p^d := by
  rw [card_image_of_injective _ (monicCandidate_injective d)]
  simp

def menuDegree (p Λ K : ℕ) : ℕ := Nat.clog p (8*(Λ+1)*p^(4*K))

theorem menuDegree_pos (Λ K : ℕ) : 0< menuDegree p Λ K := by
  apply Nat.clog_pos (Fact.out : p.Prime).one_lt
  have hp : 0< p^(4*K) := pow_pos (Fact.out : p.Prime).pos _
  nlinarith

theorem menu_field_lower (Λ K : ℕ) :
    8*(Λ+1)*p^(4*K)≤ p^(menuDegree p Λ K) :=
  Nat.le_pow_clog (Fact.out : p.Prime).one_lt _

theorem menu_field_upper (Λ K : ℕ) :
    p^(menuDegree p Λ K)≤8*p^(4*K+1)*(Λ+1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hpos := menuDegree_pos (p := p) Λ K
  have ht : 1<8*(Λ+1)*p^(4*K) := by
    have hh := pow_pos (Fact.out : p.Prime).pos (4*K)
    nlinarith
  have hprev := Nat.pow_pred_clog_lt_self hp ht
  have he : menuDegree p Λ K=(menuDegree p Λ K).pred+1 := Nat.succ_pred_eq_of_pos hpos |>.symm
  calc
    _ = p^(menuDegree p Λ K).pred*p := by
      conv_lhs => rw [he]
      rw [pow_succ]
    _ ≤ (8*(Λ+1)*p^(4*K))*p := Nat.mul_le_mul_right p (by simpa only [menuDegree] using hprev.le)
    _ = _ := by rw [pow_succ]; ring

end ThreeSum.TernaryExtensionEncoding
end

section
/-! unit: Submission.ThreeSum.TernaryExtensionRelations (from Submission/Submission/ThreeSum/TernaryExtensionRelations.lean) -/

/-! Exact bounded factor and quotient relations used by exhaustive machine searches. -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

theorem irreducible_iff_no_monic_factors {d : ℕ} {f : (ZMod p)[X]}
    (hf : f.Monic) (hdeg : f.natDegree=d) (hd : 0< d) :
    Irreducible f ↔ ∀ e, 0< e → e< d →
      ∀ (a : Fin e → ZMod p) (b : Fin (d-e) → ZMod p),
        monicCandidate a*monicCandidate b≠f := by
  constructor
  · intro hI e he hed a b hab
    rcases hI.2 hab.symm with hu | hu
    · have hz := natDegree_eq_zero_of_isUnit hu
      rw [monicCandidate_degree] at hz
      omega
    · have hz := natDegree_eq_zero_of_isUnit hu
      rw [monicCandidate_degree] at hz
      omega
  · intro h
    apply hf.irreducible_iff_natDegree.mpr
    refine ⟨?_,?_⟩
    · intro he
      rw [he,natDegree_one] at hdeg
      omega
    · intro g k hg hk hprod
      by_cases hz : g.natDegree=0
      · exact Or.inl hz
      by_cases hz' : k.natDegree=0
      · exact Or.inr hz'
      have hsum : g.natDegree+k.natDegree=d := by rw [← hdeg,← hprod,hg.natDegree_mul hk]
      have he : 0< g.natDegree := by omega
      have hed : g.natDegree< d := by omega
      have hkdeg : k.natDegree=d-g.natDegree := by omega
      exfalso
      apply h g.natDegree he hed (fun i => g.coeff i.val) (fun i => k.coeff i.val)
      rw [monicCandidate_of_monic hg rfl,monicCandidate_of_monic hk hkdeg,hprod]

theorem coefficients_mk_vector {f : (ZMod p)[X]} (hf : f.Monic)
    (a : Fin f.natDegree → ZMod p) :
    coefficients hf (AdjoinRoot.mk f (vectorPolynomial a))=a := by
  funext i
  change (vectorPolynomial a %ₘ f).coeff i.val=a i
  rw [(modByMonic_eq_self_iff hf).mpr (by
    simpa only [degree_eq_natDegree hf.ne_zero] using vectorPolynomial_degree_lt a)]
  exact vectorPolynomial_coeff a i

theorem vectorPolynomial_of_natDegree_lt {d : ℕ} {f : (ZMod p)[X]}
    (hf : f.natDegree< d) : vectorPolynomial (fun i : Fin d => f.coeff i.val)=f := by
  ext k
  by_cases hk : k< d
  · exact vectorPolynomial_coeff _ ⟨k,hk⟩
  · have hg : (vectorPolynomial (fun i : Fin d => f.coeff i.val)).coeff k=0 := by
      apply coeff_eq_zero_of_degree_lt
      exact (vectorPolynomial_degree_lt _).trans_le (by exact_mod_cast Nat.le_of_not_lt hk)
    rw [hg,coeff_eq_zero_of_natDegree_lt (by omega)]

def remainderRelation {f : (ZMod p)[X]}
    (a b h r : Fin f.natDegree → ZMod p) : Prop :=
  vectorPolynomial a*vectorPolynomial b=vectorPolynomial h*f+vectorPolynomial r

theorem remainderRelation_correct {f : (ZMod p)[X]} (hf : f.Monic)
    (a b h r : Fin f.natDegree → ZMod p) (hr : remainderRelation a b h r) :
    coefficients hf ((coefficients hf).symm a*(coefficients hf).symm b)=r := by
  have ha : (coefficients hf).symm a=AdjoinRoot.mk f (vectorPolynomial a) :=
    (LinearEquiv.symm_apply_eq (coefficients hf)).mpr (coefficients_mk_vector hf a).symm
  have hb : (coefficients hf).symm b=AdjoinRoot.mk f (vectorPolynomial b) :=
    (LinearEquiv.symm_apply_eq (coefficients hf)).mpr (coefficients_mk_vector hf b).symm
  rw [ha,hb,← map_mul]
  change vectorPolynomial a*vectorPolynomial b=vectorPolynomial h*f+vectorPolynomial r at hr
  rw [hr,map_add,map_mul,AdjoinRoot.mk_self,mul_zero,zero_add]
  exact coefficients_mk_vector hf r

theorem remainderRelation_exists {f : (ZMod p)[X]} (hf : f.Monic)
    (hd : 0< f.natDegree) (a b : Fin f.natDegree → ZMod p) :
    ∃ h r : Fin f.natDegree → ZMod p, remainderRelation a b h r := by
  let z := vectorPolynomial a*vectorPolynomial b
  have hv (c : Fin f.natDegree → ZMod p) : (vectorPolynomial c).natDegree< f.natDegree := by
    by_cases hz : vectorPolynomial c=0
    · simpa only [hz,natDegree_zero] using hd
    · exact (natDegree_lt_iff_degree_lt hz).mpr (vectorPolynomial_degree_lt c)
  have ha := hv a
  have hb := hv b
  have hz : z.natDegree<2*f.natDegree := by
    exact (natDegree_mul_le.trans_lt (by omega))
  have hq : (z /ₘ f).natDegree< f.natDegree := by rw [natDegree_divByMonic z hf]; omega
  have hf1 : f≠1 := by intro h; rw [h,natDegree_one] at hd; omega
  have hrem := natDegree_modByMonic_lt z hf hf1
  refine ⟨fun i => (z /ₘ f).coeff i.val,fun i => (z %ₘ f).coeff i.val,?_⟩
  unfold remainderRelation
  rw [vectorPolynomial_of_natDegree_lt hq,vectorPolynomial_of_natDegree_lt hrem]
  change z=(z /ₘ f)*f+z %ₘ f
  rw [add_comm,mul_comm]
  exact (modByMonic_add_div z f).symm

end ThreeSum.TernaryExtensionEncoding
end

section
/-! unit: Submission.ThreeSum.TernaryExtensionDecoded (from Submission/Submission/ThreeSum/TernaryExtensionDecoded.lean) -/

/-! Physical coefficient decoding agrees with the actual quotient-field basis. -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding

open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem encode_digit {f : (ZMod p)[X]} (hf : f.Monic) (x : AdjoinRoot f)
    (i : Fin f.natDegree) :
    encode hf x/p^i.val%p=((coefficients hf) x i).val := by
  let xs := List.ofFn fun j => ((coefficients hf) x j).val
  have hb : ∀ n∈xs, n< p := by
    intro n hn
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hn
    exact ZMod.val_lt _
  have hh : (xs.drop i.val).head?=some (((coefficients hf) x i).val) := by
    simp [xs,List.head?_drop,List.getElem?_ofFn,i.isLt]
  change Nat.ofDigits p xs/p^i.val%p=_
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i.val (Fact.out : p.Prime).pos xs hb,
    Nat.ofDigits_mod_eq_head!,List.head!_of_head? hh,Nat.mod_eq_of_lt (ZMod.val_lt _)]

theorem decode_encoded {f : (ZMod p)[X]} (hf : f.Monic) (x : AdjoinRoot f) :
    (fun i : Fin f.natDegree => ((encode hf x/p^i.val%p : ℕ) : ZMod p))=
      coefficients hf x := by
  funext i
  rw [encode_digit]
  exact ZMod.natCast_zmod_val _

theorem mk_decoded {f : (ZMod p)[X]} (hf : f.Monic) (x : AdjoinRoot f) :
    AdjoinRoot.mk f (vectorPolynomial
      (fun i : Fin f.natDegree => ((encode hf x/p^i.val%p : ℕ) : ZMod p)))=x := by
  rw [decode_encoded]
  apply (coefficients hf).injective
  exact coefficients_mk_vector hf _

theorem quotient_product_of_relation {f : (ZMod p)[X]} (hf : f.Monic)
    (x y : AdjoinRoot f) (h r : Fin f.natDegree → ZMod p)
    (hr : remainderRelation (coefficients hf x) (coefficients hf y) h r) :
    coefficients hf (x*y)=r := by
  simpa only [LinearEquiv.symm_apply_apply] using
    remainderRelation_correct hf (coefficients hf x) (coefficients hf y) h r hr

end ThreeSum.TernaryExtensionEncoding
end

section
/-! unit: Submission.ThreeSum.TernaryCoefficientCodes (from Submission/Submission/ThreeSum/TernaryCoefficientCodes.lean) -/

/-! Literal base-p coefficient codes enumerate every polynomial candidate. -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding

open Polynomial
variable {p : ℕ} [Fact p.Prime]

def coefficientCode {d : ℕ} (a : Fin d → ZMod p) : ℕ :=
  Nat.ofDigits p (List.ofFn fun i => (a i).val)

def coefficientVector (d code : ℕ) : Fin d → ZMod p :=
  fun i => ((code/p^i.val%p : ℕ) : ZMod p)

theorem coefficientCode_lt {d : ℕ} (a : Fin d → ZMod p) : coefficientCode a< p^d := by
  have h := Nat.ofDigits_lt_base_pow_length (Fact.out : p.Prime).one_lt
    (l := List.ofFn fun i => (a i).val) (by
      intro n hn
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
      exact ZMod.val_lt _)
  simpa only [coefficientCode,List.length_ofFn] using h

theorem coefficientCode_digit {d : ℕ} (a : Fin d → ZMod p) (i : Fin d) :
    coefficientCode a/p^i.val%p=(a i).val := by
  let xs := List.ofFn fun j => (a j).val
  have hb : ∀ n∈xs, n< p := by
    intro n hn
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hn
    exact ZMod.val_lt _
  have hh : (xs.drop i.val).head?=some ((a i).val) := by
    simp [xs,List.head?_drop,i.isLt]
  change Nat.ofDigits p xs/p^i.val%p=_
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i.val (Fact.out : p.Prime).pos xs hb,
    Nat.ofDigits_mod_eq_head!,List.head!_of_head? hh,Nat.mod_eq_of_lt (ZMod.val_lt _)]

theorem coefficientVector_code {d : ℕ} (a : Fin d → ZMod p) :
    coefficientVector d (coefficientCode a)=a := by
  funext i
  simp only [coefficientVector,coefficientCode_digit,ZMod.natCast_zmod_val]

theorem coefficientCode_injective (d : ℕ) :
    Function.Injective (coefficientCode (p := p) (d := d)) := by
  intro a b h
  rw [← coefficientVector_code a,← coefficientVector_code b,h]

def coefficientEquiv (d : ℕ) : (Fin d → ZMod p) ≃ Fin (p^d) :=
  Equiv.ofBijective (fun a => ⟨coefficientCode a,coefficientCode_lt a⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => coefficientCode_injective d (congrArg Fin.val h),by simp⟩)

theorem code_coefficientVector {d code : ℕ} (hc : code< p^d) :
    coefficientCode (coefficientVector (p := p) d code)=code := by
  obtain ⟨a,ha⟩ := (coefficientEquiv (p := p) d).surjective ⟨code,hc⟩
  have he : coefficientCode a=code := congrArg Fin.val ha
  rw [← he,coefficientVector_code]

theorem code_high_digit_zero {d code k : ℕ} (hc : code< p^d) (hk : d≤ k) :
    code/p^k%p=0 := by
  have hpow : p^d≤ p^k := Nat.pow_le_pow_right (by have := (Fact.out : p.Prime).one_lt; omega) hk
  rw [Nat.div_eq_of_lt (hc.trans_le hpow)]
  simp

def monicOfCode (d code : ℕ) : (ZMod p)[X] := monicCandidate (coefficientVector d code)

theorem exists_irreducible_code (d : ℕ) (hd : 0< d) :
    ∃ code < p^d, Irreducible (monicOfCode (p := p) d code) := by
  obtain ⟨a,ha⟩ := exists_irreducible_candidate (p := p) d hd
  refine ⟨coefficientCode a,coefficientCode_lt a,?_⟩
  simpa only [monicOfCode,coefficientVector_code] using ha

end ThreeSum.TernaryExtensionEncoding
end

section
/-! unit: Submission.ThreeSum.TernaryExtensionProductSemantics (from Submission/Submission/ThreeSum/TernaryExtensionProductSemantics.lean) -/

/-! The physical modular coefficient loop computes genuine Fp polynomial products. -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding

open Polynomial Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

def arrayPolynomial (n : ℕ) (a : ℕ → ℕ) : (ZMod p)[X] :=
  ∑ i ∈ range n, monomial i (a i : ZMod p)

theorem arrayPolynomial_coeff (n k : ℕ) (a : ℕ → ℕ) :
    (arrayPolynomial (p := p) n a).coeff k=if k< n then (a k : ZMod p) else 0 := by
  simp [arrayPolynomial,finsetSum_coeff,coeff_monomial]

theorem arrayPolynomial_product_coeff (n m k : ℕ) (a b : ℕ → ℕ) :
    (arrayPolynomial (p := p) n a*arrayPolynomial m b).coeff k=
      (LightPolynomialCoefficient.coefficient p a b n m k : ZMod p) := by
  simp only [arrayPolynomial,Finset.sum_mul,Finset.mul_sum,finsetSum_coeff,
    monomial_mul_monomial,coeff_monomial]
  simp only [LightPolynomialCoefficient.coefficient,ZMod.natCast_mod,
    LightPolynomialCoefficient.rawCoefficient,Nat.cast_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [LightPolynomialCoefficient.term,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero]
  by_cases h : i≤ k ∧ k-i< m
  · rw [if_pos h]
    rw [sum_eq_single (k-i)]
    · simp [show i+(k-i)=k by omega]
    · intro j hj hne
      simp [show i+j≠k by omega]
    · intro hn
      exact False.elim (hn (mem_range.mpr h.2))
  · rw [if_neg h]
    apply sum_eq_zero
    intro j hj
    have hjm := mem_range.mp hj
    simp [show i+j≠k by omega]

theorem arrayPolynomial_eq_vector {d : ℕ} (a : Fin d → ZMod p) :
    arrayPolynomial d (fun i => if h : i< d then (a ⟨i,h⟩).val else 0)=
      vectorPolynomial a := by
  unfold arrayPolynomial vectorPolynomial
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [i.isLt]

theorem product_valid_coefficients (a b expected : ℕ → ℕ) (n m len : ℕ)
    (h : LightPolynomialProductCheck.Valid p a b expected n m len) :
    ∀ k < len, (arrayPolynomial (p := p) n a*arrayPolynomial m b).coeff k=
      (expected k : ZMod p) := by
  intro k hk
  rw [arrayPolynomial_product_coeff]
  have hh := h k hk
  change expected k=LightPolynomialCoefficient.coefficient p a b n m k at hh
  exact congrArg (fun z : ℕ => (z : ZMod p)) hh.symm

end ThreeSum.TernaryExtensionEncoding
end

section
/-! unit: Submission.ThreeSum.TernaryMonicCodes (from Submission/Submission/ThreeSum/TernaryMonicCodes.lean) -/

/-! The concrete monic code is exactly the low coefficient code plus p^degree. -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding
open Polynomial Finset
variable {p : ℕ} [Fact p.Prime]

def monicVector {d : ℕ} (a : Fin d → ZMod p) : Fin (d+1) → ZMod p :=
  Fin.lastCases 1 a

theorem monicVector_code {d : ℕ} (a : Fin d → ZMod p) :
    coefficientCode (monicVector a)=coefficientCode a+p^d := by
  unfold coefficientCode
  rw [List.ofFn_succ_last]
  simp [monicVector,Nat.ofDigits_append,ZMod.val_one,
    Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]

theorem monicVector_polynomial {d : ℕ} (a : Fin d → ZMod p) :
    vectorPolynomial (monicVector a)=monicCandidate a := by
  unfold vectorPolynomial monicCandidate
  rw [Fin.sum_univ_castSucc]
  simp [monicVector,vectorPolynomial,monomial_one_right_eq_X_pow,add_comm]

theorem decode_monic_code {d code : ℕ} (hc : code< p^d) :
    coefficientVector (p := p) (d+1) (code+p^d)=monicVector (coefficientVector d code) := by
  have he : coefficientCode (monicVector (coefficientVector (p := p) d code))=code+p^d := by
    rw [monicVector_code,code_coefficientVector hc]
  rw [← he,coefficientVector_code]

theorem arrayPolynomial_as_vector (n : ℕ) (a : ℕ → ℕ) :
    arrayPolynomial (p := p) n a=vectorPolynomial (fun i : Fin n => (a i.val : ZMod p)) := by
  unfold arrayPolynomial vectorPolynomial
  rw [← Fin.sum_univ_eq_sum_range]

theorem actual_monic_polynomial {d code : ℕ} (hc : code< p^d) :
    arrayPolynomial (p := p) (d+1) (fun k => (code+p^d)/p^k%p)=monicOfCode d code := by
  rw [arrayPolynomial_as_vector]
  change vectorPolynomial (coefficientVector (d+1) (code+p^d))=monicOfCode d code
  rw [decode_monic_code hc,monicVector_polynomial]
  rfl

theorem decode_field_code {f : (ZMod p)[X]} (hf : f.Monic) (code : Fin (p^f.natDegree)) :
    coefficients hf ((encodedEquiv hf).symm code)=coefficientVector f.natDegree code.val := by
  have he : encode hf ((encodedEquiv hf).symm code)=code.val :=
    congrArg Fin.val ((encodedEquiv hf).apply_symm_apply code)
  have h := decode_encoded hf ((encodedEquiv hf).symm code)
  rw [he] at h
  exact h.symm

end ThreeSum.TernaryExtensionEncoding
end

section
/-! unit: Submission.ThreeSum.LightPolynomialProductArray (from Submission/Submission/ThreeSum/LightPolynomialProductArray.lean) -/

namespace ThreeSum.LightPolynomialProductArray
open Light

def body (pCoefficient : ℕ) : Stmt :=
  .for 7 (v 4) (
    (Stmt.seq (
    .call pCoefficient [v 0,v 1,v 2,v 3,v 7,v 5] 8 ) (
    .store ((Expr.op Op.add (v 6 ) ( v 7))) (v 8))))

def time (n p len : ℕ) : ℕ := len*(LightPolynomialCoefficient.reducedTime n p+100)+10

def Inv (μ : ℕ → ℤ) (srcA srcB n m len p dst : ℕ) (f g : ℕ → ℕ)
    (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ), σ=⟨frame [srcA,srcB,n,m,len,p,dst,i,r],ν⟩ ∧
    (∀ k < i, ν (dst+k)=(LightPolynomialCoefficient.coefficient p f g n m k : ℤ)) ∧
    SameOutside μ ν dst len

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem meets {proc pCoefficient pRaw pDigit pDivide srcA srcB dst n m len p : ℕ}
    (hp : P[proc]?=some (body pCoefficient))
    (hcoeff : P[pCoefficient]?=some (LightPolynomialCoefficient.reducedBody pRaw pDigit))
    (hraw : P[pRaw]?=some LightPolynomialCoefficient.body)
    (hdigit : P[pDigit]?=some (LightRadixDigit.body pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (μ : ℕ → ℤ) (f g : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word) (hd : depth+2< lim.depth)
    (hA : srcA+n≤ dst) (hB : srcB+m≤ dst) (hD : dst+len≤ lim.space)
    (hreadA : ∀ i < n, μ (srcA+i)=(f i : ℤ))
    (hreadB : ∀ i < m, μ (srcB+i)=(g i : ℤ))
    (hf : ∀ i < n, f i< p) (hg : ∀ i < m, g i< p)
    (hword : ((20*((n+1)*(p+1)^2+len+m+10) : ℕ) : ℤ)≤ lim.word) :
    Meets lim P proc depth [srcA,srcB,n,m,len,p,dst] μ (time n p len)
      (fun _ ν => (∀ k < len, ν (dst+k)=(LightPolynomialCoefficient.coefficient p f g n m k : ℤ)) ∧
        SameOutside μ ν dst len) := by
  apply Meets.of_body hp
  unfold body time
  refine Ends.for (Inv μ srcA srcB n m len p dst f g) len
    (LightPolynomialCoefficient.reducedTime n p+90) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro k hk; omega
  case round =>
    rintro j _ hj _ ⟨old,ν,rfl,written,kept⟩
    have hwordJ : ((20*((n+1)*(p+1)^2+j+m+10) : ℕ) : ℤ)≤ lim.word := by omega
    have hrA (i : ℕ) (hi : i< n) : ν (srcA+i)=(f i : ℤ) :=
      (kept _ (Or.inl (by omega))).trans (hreadA i hi)
    have hrB (i : ℕ) (hi : i< m) : ν (srcB+i)=(g i : ℤ) :=
      (kept _ (Or.inl (by omega))).trans (hreadB i hi)
    have hbudget : (LightPolynomialCoefficient.coefficient p f g n m j : ℤ)≤ lim.word := by
      have hh := Nat.mod_le (LightPolynomialCoefficient.rawCoefficient f g n m j) p
      have hb := LightPolynomialCoefficient.raw_bound f g hf hg (j := n) le_rfl (k := j)
      have hfit : n*p^2≤20*((n+1)*(p+1)^2+len+m+10) := by
        have hh : n*p^2≤(n+1)*(p+1)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
        omega
      exact (Int.ofNat_le.mpr (hh.trans (hb.trans hfit))).trans hword
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightPolynomialCoefficient.reduced_meets (depth := depth+1) hcoeff hraw hdigit hdivide ν f g hw (by omega) (by omega) (by omega) hrA hrB hf hg hwordJ) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightPolynomialCoefficient.reduced_meets (depth := depth+1) hcoeff hraw hdigit hdivide ν f g hw (by omega) (by omega) (by omega) hrA hrB hf hg hwordJ) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPolynomialCoefficient.reducedTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightPolynomialCoefficient.reducedTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightPolynomialCoefficient.reducedTime] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hresult,hν₁⟩; try with_unfolding_none refine Ends.skip ?_))
    subst ν₁
    subst result
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+j) (LightPolynomialCoefficient.coefficient p f g n m j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,(LightPolynomialCoefficient.coefficient p f g n m j : ℤ),
      Function.update ν (dst+j) (LightPolynomialCoefficient.coefficient p f g n m j : ℤ),
      by simp [update_frame_setLocal],?_,kept.update ⟨by omega,by omega⟩ _⟩
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · rw [Function.update_of_ne (by omega)]
      exact written k hk
    · simp
  case done => rintro _ _ ⟨r,ν,rfl,written,kept⟩; exact ⟨written,kept⟩
  case bound => rintro j _ _ _ ⟨r,ν,rfl,_,_⟩; ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

end ThreeSum.LightPolynomialProductArray
end

section
/-! unit: Submission.ThreeSum.LightPrimeCoefficient (from Submission/Submission/ThreeSum/LightPrimeCoefficient.lean) -/

/-! Actual modular arithmetic on prime-field coefficient representatives.
The modulus is supplied as an ordinary natural word; all divisions are the
already costed finite counting procedure. -/
namespace ThreeSum.LightPrimeCoefficient
set_option maxRecDepth 3000
open Light
variable {lim : Limits} {P : Program} {d : ℕ}

/-- `acc + x*y (mod p)`, for coefficients represented in `[0,p)`. -/
def mulAddBody (pDivide : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDivide [(Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 1 ) ( v 2)))),v 3] 4 ) (
  .set 0 ((Expr.op Op.add (v 0 ) ( (Expr.op Op.sub ((Expr.op Op.mul (v 1 ) ( v 2)) ) ( (Expr.op Op.mul (v 4 ) ( v 3)))))))
))

def word (p : ℕ) : ℕ := 4*(p+1)^2

def mulAddTime (p : ℕ) : ℕ := 20*(p+1)^2+100

theorem mulAdd_meets {pMain pDivide acc x y p : ℕ}
    (hmain : P[pMain]?=some (mulAddBody pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body) (μ : ℕ → ℤ)
    (hd : d< lim.depth) (hp : 0< p) (ha : acc< p) (hx : x< p) (hy : y< p)
    (hword : (word p : ℤ)≤ lim.word) :
    Meets lim P pMain d [acc,x,y,p] μ (mulAddTime p)
      (fun r ν => r=(((acc+x*y)%p : ℕ) : ℤ) ∧ ν=μ) := by
  let n := acc+x*y
  have hn : n≤(p+1)^2 := by dsimp [n]; nlinarith
  have hprod : (n/p)*p≤ n := Nat.div_mul_le_self n p
  have hq : n/p≤ n := Nat.div_le_self n p
  have hmod : n%p≤ n := Nat.mod_le n p
  have hb (z : ℕ) (hz : z≤ word p) : (z : ℤ)≤ lim.word :=
    (Int.ofNat_le.mpr hz).trans hword
  have hacc := hb acc (by unfold word; nlinarith)
  have hxx := hb x (by unfold word; nlinarith)
  have hyy := hb y (by unfold word; nlinarith)
  have hpp := hb p (by unfold word; nlinarith)
  have hxy := hb (x*y) (by unfold word; nlinarith)
  have hnn := hb n (by unfold word; nlinarith)
  have hqq := hb (n/p) (by unfold word; nlinarith)
  have hpprod := hb ((n/p)*p) (by unfold word; nlinarith)
  have hmodWord := hb (n%p) (by unfold word; nlinarith)
  have hdivideWord := hb (n+p+2) (by unfold word; nlinarith)
  have hnInt : (acc : ℤ)+(x : ℤ)*(y : ℤ)=(n : ℤ) := by simp [n]
  have hprodInt : (((n/p : ℕ) : ℤ)*(p : ℤ))=(((n/p)*p : ℕ) : ℤ) := by push_cast; rfl
  have hrem : (n : ℤ)-((n/p : ℕ) : ℤ)*(p : ℤ)=((n%p : ℕ) : ℤ) := by
    have hh : n%p+(n/p)*p=n := by simpa only [Nat.mul_comm] using Nat.mod_add_div n p
    have hz : ((n%p : ℕ) : ℤ)+((n/p : ℕ) : ℤ)*(p : ℤ)=(n : ℤ) := by exact_mod_cast hh
    omega
  have htimeBound : (acc+x*y)/p≤ p^2+2*p+1 := by have hh := hq.trans hn; dsimp [n] at hh; nlinarith
  have hprodIntWord : (n : ℤ)/(p : ℤ)*(p : ℤ)≤ lim.word := by
    simpa only [Int.natCast_mul,Int.natCast_ediv] using hpprod
  have hprodIntNonneg : 0≤(n : ℤ)/(p : ℤ)*(p : ℤ) := by positivity
  apply Meets.of_body hmain
  unfold mulAddBody mulAddTime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSmallDivide.meets (d := d+1) (a := n) (b := p) hdivide μ hdivideWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSmallDivide.meets (d := d+1) (a := n) (b := p) hdivide μ hdivideWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro q ν ⟨hqval,hν⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν
  subst q
  have hremExpanded : (acc : ℤ)+(x : ℤ)*(y : ℤ)-((n/p : ℕ) : ℤ)*(p : ℤ)=((n%p : ℕ) : ℤ) := by simpa only [hnInt] using hrem
  simp only [Int.natCast_ediv] at hremExpanded
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (n%p : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hprodInt, hremExpanded, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hprodInt, hremExpanded, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hprodInt, hremExpanded, LightSmallDivide.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,rfl⟩

end ThreeSum.LightPrimeCoefficient
end

section
/-! unit: Submission.ThreeSum.LightPrimeAddArray (from Submission/Submission/ThreeSum/LightPrimeAddArray.lean) -/

namespace ThreeSum.LightPrimeAddArray
open Light

def body (pMulAdd : ℕ) : Stmt :=
  .for 5 (v 3) (
    (Stmt.seq (
    .call pMulAdd [M ((Expr.op Op.add (v 0 ) ( v 5))),k 1,M ((Expr.op Op.add (v 1 ) ( v 5))),v 4] 6 ) (
    .store ((Expr.op Op.add (v 2 ) ( v 5))) (v 6))))

def time (n p : ℕ) : ℕ := n*(LightPrimeCoefficient.mulAddTime p+60)+10

def Inv (μ : ℕ → ℤ) (srcA srcB dst n p : ℕ) (f g : ℕ → ℕ)
    (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ), σ=⟨frame [srcA,srcB,dst,n,p,i,r],ν⟩ ∧
    (∀ j < i, ν (dst+j)=(((f j+g j)%p : ℕ) : ℤ)) ∧ SameOutside μ ν dst n

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem meets {proc pMulAdd pDivide srcA srcB dst n p : ℕ}
    (hp : P[proc]?=some (body pMulAdd))
    (hadd : P[pMulAdd]?=some (LightPrimeCoefficient.mulAddBody pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (μ : ℕ → ℤ) (f g : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word) (hd : depth+1< lim.depth) (hpp : 1< p)
    (hA : srcA+n≤ dst) (hB : srcB+n≤ dst) (hD : dst+n≤ lim.space)
    (hreadA : ∀ i < n, μ (srcA+i)=(f i : ℤ))
    (hreadB : ∀ i < n, μ (srcB+i)=(g i : ℤ))
    (hf : ∀ i < n, f i< p) (hg : ∀ i < n, g i< p)
    (hword : (LightPrimeCoefficient.word p : ℤ)≤ lim.word) :
    Meets lim P proc depth [srcA,srcB,dst,n,p] μ (time n p)
      (fun _ ν => (∀ i < n, ν (dst+i)=(((f i+g i)%p : ℕ) : ℤ)) ∧ SameOutside μ ν dst n) := by
  have hpWord : (p : ℤ)≤ lim.word := by
    have hh : p≤ LightPrimeCoefficient.word p := by unfold LightPrimeCoefficient.word; nlinarith
    exact (Int.ofNat_le.mpr hh).trans hword
  have h1 : (1 : ℤ)≤ lim.word := by omega
  apply Meets.of_body hp
  unfold body time
  refine Ends.for (Inv μ srcA srcB dst n p f g) n
    (LightPrimeCoefficient.mulAddTime p+50) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro j hj; omega
  case round =>
    rintro j _ hj _ ⟨old,ν,rfl,written,kept⟩
    have hrA : ν (srcA+j)=(f j : ℤ) := (kept _ (Or.inl (by omega))).trans (hreadA j hj)
    have hrB : ν (srcB+j)=(g j : ℤ) := (kept _ (Or.inl (by omega))).trans (hreadB j hj)
    have hf' := hf j hj
    have hg' := hg j hj
    have hfw : (f j : ℤ)≤ lim.word := (by exact_mod_cast (Nat.le_of_lt hf') : (f j : ℤ)≤(p : ℤ)).trans hpWord
    have hgw : (g j : ℤ)≤ lim.word := (by exact_mod_cast (Nat.le_of_lt hg') : (g j : ℤ)≤(p : ℤ)).trans hpWord
    have hresWord : (((f j+g j)%p : ℕ) : ℤ)≤ lim.word :=
      (by exact_mod_cast Nat.le_of_lt (Nat.mod_lt _ (by omega : 0< p)) : (((f j+g j)%p : ℕ) : ℤ)≤(p : ℤ)).trans hpWord
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightPrimeCoefficient.mulAdd_meets (d := depth+1) (acc := f j) (x := 1) (y := g j) (p := p) hadd hdivide ν (by omega) (by omega) hf' hpp hg' hword) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightPrimeCoefficient.mulAdd_meets (d := depth+1) (acc := f j) (x := 1) (y := g j) (p := p) hadd hdivide ν (by omega) (by omega) hf' hpp hg' hword) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrA, hrB, LightPrimeCoefficient.mulAddTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrA, hrB, LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrA, hrB, LightPrimeCoefficient.mulAddTime] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hresult,hν₁⟩; try with_unfolding_none refine Ends.skip ?_))
    subst ν₁
    have hr : result=(((f j+g j)%p : ℕ) : ℤ) := by simpa using hresult
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+j) ((f j+g j)%p : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, LightPrimeCoefficient.mulAddTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr, LightPrimeCoefficient.mulAddTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr, LightPrimeCoefficient.mulAddTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,result,Function.update ν (dst+j) (((f j+g j)%p : ℕ) : ℤ),
      by simp [update_frame_setLocal],?_,kept.update ⟨by omega,by omega⟩ _⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [Function.update_of_ne (by omega)]
      exact written i hi
    · simp
  case done => rintro _ _ ⟨r,ν,rfl,written,kept⟩; exact ⟨written,kept⟩
  case bound => rintro j _ _ _ ⟨r,ν,rfl,_,_⟩; ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

end ThreeSum.LightPrimeAddArray
end


