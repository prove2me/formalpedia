-- Prove2me | Definitions.hex_1d.hex_8c.Def_DetPermanentApprox_Alg_Scale
-- name    : DetPermanentApprox_Alg_Scale
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:09:06.091244+00:00
-- url     : https://prove2.me/theorems/1d8c474f-c0b0-5720-90b9-1e1f46b7ce06
-- title:
--   Phase A: strongly polynomial scaling and dyadic rounding
-- statement:
--   Phase A of the permanent approximation algorithm: strongly polynomial scaling and rounding of a nonnegative matrix (a replacement for the preprocessing of Lemma 4.1).
--
--   Let $A$ be a nonnegative $n\times n$ real matrix.
--
--   1. **Assignment.** A multiplicative successive-shortest-path method builds a maximum-product perfect matching: each of the $n$ phases runs $2n$ rounds of synchronous max-product Bellman–Ford on the residual graph (arcs $\mathrm{row}\,i\to\mathrm{col}\,j$ of weight $A_{ij}$ for unmatched pairs and $\mathrm{col}\,j\to\mathrm{row}\,i$ of weight $1/A_{ij}$ for matched pairs) from the free rows, picks the free column of largest value and augments along a tight walk. If some phase reaches no free column, the result is `none` (then $\operatorname{per}A=0$).
--   2. **Scaling.** A final Bellman–Ford from all rows gives values $d$; the row scalings are $X_i=d(\mathrm{row}\,i)$ and the column scalings $Y_j=1/d(\mathrm{col}\,j)$. The scaled matrix is $B_{ij}=A_{ij}X_iY_j$.
--   3. **Rounding.** With precision $p=\lceil\log_2(n\cdot n!)\rceil+s$, each entry is rounded up to the dyadic grid with a full-support floor:
--   $$C_{ij}=\frac{\max\big(\lceil B_{ij}2^p\rceil,1\big)}{2^p}.$$
--
--   The intended guarantees are $0\le B_{ij}\le 1$ with equality along a permutation, $\operatorname{per}B=\prod_iX_i\prod_jY_j\operatorname{per}A$, and $\operatorname{per}B\le\operatorname{per}C\le(1+2^{-s})\operatorname{per}B$.
-- source:
--   Dong–Jain, STOC 2027 #704, Section 4, Lemma 4.1 (scaling and rounding step), implemented by a multiplicative successive-shortest-path (Hungarian-type) assignment algorithm

import Mathlib
import Definitions.hex_c9.hex_97.Def_DetPermanentApprox_Main_Parameters

/-!
Phase A of the algorithm used for the main theorem (replacing the Linial–Samorodnitsky–Wigderson
preprocessing in Lemma 4.1 of Dong–Jain, STOC 2027 #704): a multiplicative successive-shortest-path
assignment algorithm, a final Bellman–Ford computation of dual scalings `X, Y`, and upward dyadic
rounding with a full-support floor `2^{-p}`.

All values are exact reals (rationals when the input is rational); every number produced is a
product of input entries and their inverses along a walk of length at most `2n`.
-/

namespace DetPermanentApprox.Alg

open DetPermanentApprox.Main
open scoped BigOperators

noncomputable section

/-! ### Generic synchronous Bellman–Ford (max-product) with improvement levels -/

section BF

variable {V : Type}

/-- `max b (f u₁) (f u₂) ...` over a list, left to right. -/
def maxFold (L : List V) (f : V → ℝ) (b : ℝ) : ℝ :=
  L.foldl (fun m u => max m (f u)) b

/-- One synchronous relaxation round (round number `k`, producing round `k+1`): new value
`d' v = max (d v) (max_u d u * a u v)`; the level of `v` becomes `k+1` on strict improvement. -/
def bfRound (L : List V) (a : V → V → ℝ) (k : ℕ) (st : (V → ℝ) × (V → ℕ)) :
    (V → ℝ) × (V → ℕ) :=
  let d' : V → ℝ := fun v => maxFold L (fun u => st.1 u * a u v) (st.1 v)
  (d', fun v => if st.1 v < d' v then k + 1 else st.2 v)

/-- State after `k` rounds from initial values `init` (all levels `0`). -/
def bfRun (L : List V) (a : V → V → ℝ) (init : V → ℝ) : ℕ → (V → ℝ) × (V → ℕ)
  | 0 => (init, fun _ => 0)
  | k + 1 => bfRound L a k (bfRun L a init k)

end BF

/-! ### Vertices, matchings, residual graphs -/

variable {n : ℕ}

/-- Fixed vertex order: rows then columns. -/
def vlist (n : ℕ) : List (Vertex n) :=
  List.ofFn (fun i : Fin n => (Sum.inl i : Vertex n)) ++
    List.ofFn (fun j : Fin n => (Sum.inr j : Vertex n))

/-- A partial matching, stored as the column mate of each row. -/
abbrev RowMate (n : ℕ) := Fin n → Option (Fin n)

/-- Column `j` is unmatched. -/
def colFree (M : RowMate n) (j : Fin n) : Prop := ∀ i, M i ≠ some j

instance (M : RowMate n) (j : Fin n) : Decidable (colFree M j) := by
  unfold colFree; infer_instance

/-- Residual arc weights: row `i → col j` with weight `A i j` for unmatched pairs, and
col `j → row i` with weight `1 / A i j` for matched pairs. -/
def phaseArc (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) : Vertex n → Vertex n → ℝ
  | .inl i, .inr j => if M i = some j then 0 else A i j
  | .inr j, .inl i => if M i = some j then 1 / A i j else 0
  | _, _ => 0

/-- Sources of a phase: the free rows (value `1`). -/
def phaseInit (M : RowMate n) : Vertex n → ℝ
  | .inl i => if M i = none then 1 else 0
  | .inr _ => 0

/-- Bellman–Ford state of a phase after `2n` rounds. -/
def phaseBF (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) : (Vertex n → ℝ) × (Vertex n → ℕ) :=
  bfRun (vlist n) (phaseArc A M) (phaseInit M) (2 * n)

open Classical in
/-- The free column with the largest positive value (least index on ties), if any. -/
def chooseCol (M : RowMate n) (d : Vertex n → ℝ) : Option (Fin n) :=
  (List.finRange n).foldl
    (fun best j =>
      if colFree M j ∧ 0 < d (.inr j) ∧
          (match best with | none => True | some b => d (.inr b) < d (.inr j))
      then some j else best) none

open Classical in
/-- Tight predecessor row of column `c` on a strictly lower level. -/
def predRow (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) (d : Vertex n → ℝ) (lev : Vertex n → ℕ)
    (c : Fin n) : Option (Fin n) :=
  (List.finRange n).find? (fun i => decide (M i ≠ some c ∧ 0 < A i c ∧
    d (.inl i) * A i c = d (.inr c) ∧ lev (.inl i) < lev (.inr c)))

/-- Backward walk from column `c`: the list of new matched pairs `(row, col)`. -/
def walk (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) (d : Vertex n → ℝ) (lev : Vertex n → ℕ) :
    ℕ → Fin n → List (Fin n × Fin n)
  | 0, _ => []
  | f + 1, c =>
      match predRow A M d lev c with
      | none => []
      | some r =>
          match M r with
          | none => [(r, c)]
          | some c' => (r, c) :: walk A M d lev f c'

/-- Augmentation: rematch every row of the walk to its new column. -/
def augment (M : RowMate n) (W : List (Fin n × Fin n)) : RowMate n :=
  W.foldl (fun M rc => Function.update M rc.1 (some rc.2)) M

/-- One phase; `none` if no free column is reachable. -/
def phase (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) : Option (RowMate n) :=
  let st := phaseBF A M
  match chooseCol M st.1 with
  | none => none
  | some t => some (augment M (walk A M st.1 st.2 (n + 1) t))

/-- `k` phases. -/
def sspLoop (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → RowMate n → Option (RowMate n)
  | 0, M => some M
  | k + 1, M => (phase A M).bind (sspLoop A k)

/-- Successive shortest paths: `n` phases from the empty matching. -/
def ssp (A : Matrix (Fin n) (Fin n) ℝ) : Option (RowMate n) :=
  sspLoop A n (fun _ => none)

/-- Final Bellman–Ford arcs: row `i → col j` with weight `A i j` (all pairs), and
col `j → row i` with weight `1 / A i j` for matched pairs. -/
def finalArc (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) : Vertex n → Vertex n → ℝ
  | .inl i, .inr j => A i j
  | .inr j, .inl i => if M i = some j then 1 / A i j else 0
  | _, _ => 0

/-- All rows are sources with value `1`. -/
def finalInit : Vertex n → ℝ
  | .inl _ => 1
  | .inr _ => 0

/-- Final Bellman–Ford values after `2n` rounds. -/
def finalBF (A : Matrix (Fin n) (Fin n) ℝ) (M : RowMate n) : Vertex n → ℝ :=
  (bfRun (vlist n) (finalArc A M) finalInit (2 * n)).1

/-- Phase A result: row scalings `X i = d(row i)` and column scalings `Y j = 1 / d(col j)`,
or `none` (then `per A = 0`). -/
def scaling (A : Matrix (Fin n) (Fin n) ℝ) : Option ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (ssp A).map fun M => (fun i => finalBF A M (.inl i), fun j => 1 / finalBF A M (.inr j))

/-- Scaled matrix `B i j = A i j X i Y j`. -/
def scaleMatrix (A : Matrix (Fin n) (Fin n) ℝ) (X Y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A i j * X i * Y j

/-- Rounding precision `p = ⌈log₂ (n · n!)⌉ + s`. -/
def precision (n s : ℕ) : ℕ := Nat.clog 2 (n * n.factorial) + s

/-- Upward rounding to multiples of `2^{-p}`, with floor `2^{-p}` (full support). -/
def roundUp (B : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => ((max ⌈B i j * (2 : ℝ) ^ p⌉ 1 : ℤ) : ℚ) / (2 : ℚ) ^ p

end

end DetPermanentApprox.Alg


