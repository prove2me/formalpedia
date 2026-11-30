-- Prove2me | Definitions.hex_4c.hex_80.Def_DetPermanentApprox_Alg_Eval
-- name    : DetPermanentApprox_Alg_Eval
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:52:00.323215+00:00
-- url     : https://prove2.me/theorems/4c80e560-5d01-4ba7-b947-7ae52a74d3fe
-- title:
--   Numerical evaluation of the surrogate polynomial by matching enumeration
-- statement:
--   Numerical evaluation of the surrogate polynomial $U$ of Theorem 3.1 (`matrixSurrogate`) and of its vertex Euler derivatives, by enumeration of matchings and the scalar recurrences that define $U$.
--
--   Let $C$ be an $n\times n$ rational matrix and $w_{ic}$ rational edge weights.
--
--   1. **Matching sums.** `enumSum C w j 0 ∅` is the total weight $M_j=\sum_{M}\prod_{(i,c)\in M}w_{ic}$ over the matchings $M$ of size $j$ in the support graph of $C$. These are enumerated by nested loops: rows are chosen in increasing order, each with a distinct column. `enumCov` is the same sum restricted to matchings covering a given vertex $z$.
--   2. **Scalar recurrences.** From the numbers $M_j$ one computes
--   $$s_l=\sum_{j<l}\rho^{j+1}\binom{l-1}{j}M_{j+1},$$
--   then the coefficients $\lambda_l$ by the recurrence (3.2), their derivatives by the product rule, and finally the value
--   $$U=\sum_{j<m}z_\star^{j+1}\lambda_{j+1}+\beta\sum_e w_e$$
--   and the derivatives $D_zU$.
--
--   The resulting numbers are `surrogateValue C s w` and `surrogateDerivValue C s w z`.
-- source:
--   Dong–Jain, STOC 2027 #704, Section 3, recurrence (3.2), Theorem 3.1 and Lemma 3.2 (computation of the surrogate polynomial)

import Mathlib
import Definitions.hex_f4.hex_ea.Def_DetPermanentApprox_Alg_Optimize

/-!
Numeric evaluation of the surrogate polynomial for phase B: enumeration of matchings of the
support graph of `C` by nested loops (rows in increasing order, distinct columns), and the
numeric versions of the recurrences defining `sCoefficient`, `lambdaCoefficients`,
`taylorPolynomial`, `surrogate`, and of their vertex Euler derivatives.
-/

namespace DetPermanentApprox.Alg

open DetPermanentApprox.Main
open scoped BigOperators

variable {n : ℕ}

/-- `enumSum C w j r U`: total weight `Σ ∏ w` over sets of `j` support edges `(i,c)` with
pairwise distinct rows `≥ r` and pairwise distinct columns outside `U`. Rows are chosen in
increasing order. -/
def enumSum (C : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → Fin n → ℚ) :
    ℕ → ℕ → Finset (Fin n) → ℚ
  | 0, _, _ => 1
  | j + 1, r, U => ∑ i : Fin n, if r ≤ i.val then ∑ c : Fin n,
      (if c ∉ U ∧ 0 < C i c then w i c * enumSum C w j (i.val + 1) (insert c U) else 0)
      else 0

/-- `enumCov C w z j r U`: the same sum restricted to edge sets covering the vertex `z`. -/
def enumCov (C : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → Fin n → ℚ) (z : Vertex n) :
    ℕ → ℕ → Finset (Fin n) → ℚ
  | 0, _, _ => 0
  | j + 1, r, U => ∑ i : Fin n, if r ≤ i.val then ∑ c : Fin n,
      (if c ∉ U ∧ 0 < C i c then
        w i c * ((if z = Sum.inl i ∨ z = Sum.inr c then enumSum C w j (i.val + 1) (insert c U)
          else 0) + enumCov C w z j (i.val + 1) (insert c U))
      else 0)
      else 0

/-- Numeric `s_l = Σ_{j<l} ρ^{j+1} C(l-1,j) M_{j+1}`. -/
noncomputable def numericS (K : ℚ) (M : ℕ → ℚ) (l : ℕ) : ℚ :=
  ∑ j ∈ Finset.range l, rho K ^ (j + 1) * ((l - 1).choose j : ℚ) * M (j + 1)

/-- Numeric version of `lambdaCoefficients` (entry `l-1` is `λ_l`), from the numbers `S l = s_l`. -/
noncomputable def numericLambdas (S : ℕ → ℚ) : ℕ → List ℚ
  | 0 => []
  | l + 1 =>
    let prev := numericLambdas S l
    prev ++ [S (l + 1) - 1 / ((l + 1 : ℕ) : ℚ) *
      ∑ j ∈ Finset.range l, ((j + 1 : ℕ) : ℚ) * prev.getD j 0 * S (l - j)]

/-- Derivatives of the `λ_l` (product rule applied to the recurrence), from `S l = s_l`
and `DS l = D s_l`. -/
noncomputable def numericDLambdas (S DS : ℕ → ℚ) : ℕ → List ℚ
  | 0 => []
  | l + 1 =>
    let prev := numericDLambdas S DS l
    let lam := numericLambdas S l
    prev ++ [DS (l + 1) - 1 / ((l + 1 : ℕ) : ℚ) *
      ∑ j ∈ Finset.range l, ((j + 1 : ℕ) : ℚ) *
        (prev.getD j 0 * S (l - j) + lam.getD j 0 * DS (l - j))]

/-- `Σ_{j<m} z⋆^{j+1} L_j`. -/
noncomputable def numericTaylor (K : ℚ) (m : ℕ) (L : List ℚ) : ℚ :=
  ∑ j ∈ Finset.range m, zstar K ^ (j + 1) * L.getD j 0

/-- Numeric surrogate value from the matching sums `M j` and the total weight `W`. -/
noncomputable def numericSurrogate (K : ℚ) (m : ℕ) (noEdges : Bool) (M : ℕ → ℚ) (W : ℚ) : ℚ :=
  if noEdges then 0 else
    numericTaylor K m (numericLambdas (numericS K M) m) + beta K m * W

/-- Numeric vertex derivative of the surrogate from `M j`, `DM j` (weights of size-`j`
matchings covering the vertex) and `DW` (weighted degree of the vertex). -/
noncomputable def numericDSurrogate (K : ℚ) (m : ℕ) (noEdges : Bool) (M DM : ℕ → ℚ)
    (DW : ℚ) : ℚ :=
  if noEdges then 0 else
    numericTaylor K m (numericDLambdas (numericS K M) (numericS K DM) m) + beta K m * DW

/-- Edge weight `C_ic x_i x_c` (as a function of row and column). -/
def edgeW (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) (i c : Fin n) : ℚ :=
  C i c * x (Sum.inl i) * x (Sum.inr c)

/-- Total weight of the support edges. -/
def totalW (C : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ c : Fin n, if 0 < C i c then w i c else 0

/-- Weighted degree of a vertex in the support graph. -/
def degW (C : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → Fin n → ℚ) (z : Vertex n) : ℚ :=
  ∑ i : Fin n, ∑ c : Fin n, if 0 < C i c ∧ (z = Sum.inl i ∨ z = Sum.inr c) then w i c else 0

/-- The support graph has no edges. -/
def noEdgesQ (C : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun c => decide (C i c ≤ 0)

/-- Value of the surrogate `U` of `C` at edge weights `w`, computed by enumeration and the
numeric recurrences (only `enumSum C w j 0 ∅` for `1 ≤ j ≤ matrixDegree s` is used). -/
noncomputable def surrogateValue (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ)
    (w : Fin n → Fin n → ℚ) : ℚ :=
  numericSurrogate (degreeCutoff s) (matrixDegree s) (noEdgesQ C)
    (fun j => enumSum C w j 0 ∅) (totalW C w)

/-- Value of the vertex derivative `D_z U` of the surrogate at edge weights `w`. -/
noncomputable def surrogateDerivValue (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ)
    (w : Fin n → Fin n → ℚ) (z : Vertex n) : ℚ :=
  numericDSurrogate (degreeCutoff s) (matrixDegree s) (noEdgesQ C)
    (fun j => enumSum C w j 0 ∅) (fun j => enumCov C w z j 0 ∅) (degW C w z)

end DetPermanentApprox.Alg


