-- Prove2me | Definitions.hex_15.hex_ee.Def_PurifMetrology_hcrb
-- name    : PurifMetrology_hcrb
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:52.033965+00:00
-- url     : https://prove2.me/theorems/15eedd06-1a5c-5e22-8759-c86cec651586
-- title:
--   Eqs. (4)–(5) — the Holevo Cramér–Rao bound $C_H(\rho_\theta, W)$
-- statement:
--   For a family ρ of n×n density matrices on ℝ^ι and a real cost matrix W, the HCRB value is
--
--   C_H(ρ_x, W) := inf_X Tr(W Re[Z(X)]) + ‖√W Im[Z(X)] √W‖₁,
--
--   where X = {X_i}_{i∈ι} ranges over families of Hermitian operators with Tr(X_i ∂_jρ_x) = δ_ij for all i, j (Eq. (4)), Z(X)_ij = Tr(ρ_x X_i X_j), Re and Im are taken entrywise, √W is the positive semidefinite square root (through the spectral decomposition of the symmetric W) and ‖A‖₁ = Tr √(AᵀA) is the trace norm.
--
--   **Formalization Note** The paper writes min; the definition is the infimum (sInf) of the objective values. For W ⪰ 0 all values are ≥ 0, so the set is bounded below; it is nonempty when Eq. (4) is solvable, which holds whenever {∂_jρ_x} are linearly independent. If the set were empty, sInf would return 0; no statement of the mission uses hcrb at such a point.
-- source:
--   arXiv:2605.03975v3, Eqs. (4)–(5), p. 2

import Mathlib
import Definitions.hex_37.hex_22.Def_PurifMetrology_qfim

/-!
# The Holevo Cramér–Rao bound `C_H(ρ, W)`, Eqs. (4)–(5)

Sisi Zhou, *Quantum metrology of mixed states via purification*, arXiv:2605.03975v3,
Eqs. (4)–(5), p. 2.

`C_H(ρ_x, W) := min_X Tr(W Re[Z(X)]) + ‖√W Im[Z(X)] √W‖₁` over families `X = {X_i}_{i ∈ ι}` of
Hermitian operators with `Tr(X_i ∂_j ρ_x) = δ_ij` for all `i, j` (Eq. (4)), where
`Z(X)_ij = Tr(ρ_x X_i X_j)`.  The paper's `min` is formalized as the infimum (`sInf`) of the set of
objective values.  For a positive semidefinite `W` every objective value is `≥ 0`, so the set is
bounded below; it is nonempty exactly when Eq. (4) is solvable.
-/

namespace PurifMetrology

open Matrix

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- The positive semidefinite square root of a real symmetric matrix through its spectral
decomposition `W = U diag(w) Uᵀ ↦ U diag(√w) Uᵀ` (value `0` if `W` is not symmetric). -/
noncomputable def psdSqrt (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  if h : W.IsHermitian then
    (h.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal (fun i => Real.sqrt (h.eigenvalues i)) *
      star (h.eigenvectorUnitary : Matrix ι ι ℝ)
  else 0

/-- The trace norm (Schatten-1 norm) `‖A‖₁ = Tr √(AᵀA)` of a real square matrix: the sum of its
singular values. -/
noncomputable def traceNorm (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- Eq. (4): `X = {X_i}` is a family of Hermitian operators with `Tr(X_i ∂ρ/∂x_j) = δ_ij`. -/
def IsHolevoFeasible (ρ : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι)
    (X : ι → Matrix n n ℂ) : Prop :=
  (∀ i, (X i).IsHermitian) ∧
    ∀ i j, (X i * pderiv ρ x j).trace = if i = j then 1 else 0

/-- `Z(X)_ij = Tr(ρ_x X_i X_j)` (Eq. (4)). -/
noncomputable def Zmat (ρ : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι)
    (X : ι → Matrix n n ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (ρ x * X i * X j).trace

/-- The objective of Eq. (5): `Tr(W Re[Z(X)]) + ‖√W Im[Z(X)] √W‖₁`. -/
noncomputable def holevoObjective (ρ : EuclideanSpace ℝ ι → Matrix n n ℂ)
    (x : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) (X : ι → Matrix n n ℂ) : ℝ :=
  (W * (Zmat ρ x X).map Complex.re).trace +
    traceNorm (psdSqrt W * (Zmat ρ x X).map Complex.im * psdSqrt W)

/-- The HCRB value `C_H(ρ_x, W)` of Eq. (5): the infimum of the objective over all `X` satisfying
Eq. (4). -/
noncomputable def hcrb (ρ : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι)
    (W : Matrix ι ι ℝ) : ℝ :=
  sInf (holevoObjective ρ x W '' {X | IsHolevoFeasible ρ x X})

end PurifMetrology


