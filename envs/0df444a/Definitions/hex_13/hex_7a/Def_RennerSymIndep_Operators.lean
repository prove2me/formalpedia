-- Prove2me | Definitions.hex_13.hex_7a.Def_RennerSymIndep_Operators
-- name    : RennerSymIndep_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:27.468041+00:00
-- url     : https://prove2.me/theorems/137afd21-a9a7-5277-872b-90713a7bb03a
-- title:
--   Trace norm $\|X\|_1$, density operators and operator-valued integrals on $\mathbb C^J$
-- statement:
--   A finite-dimensional complex Hilbert space is $\mathbb C^J$ (an orthonormal basis indexed by a finite type $J$), and an operator on it is its matrix.
--
--   - The **trace norm** $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}=\sum_i\sqrt{\lambda_i(X^\dagger X)}$ is the sum of the singular values of $X$ (full, no factor $1/2$; the paper's errors are $L_1$-distances, footnote 5, p. 3).
--   - A **density operator** is a positive semidefinite matrix of trace one.
--   - For a measure $\mu$ on a measurable space $T$ and a family $F:T\to\mathbb C^{J\times J}$, **integrability** means that every entry $\tau\mapsto F(\tau)_{ij}$ is integrable, and the **integral** $\int F\,d\mu$ is the matrix of the entrywise (complex Bochner) integrals.
--
--   **Formalization Note** For an integrable family the entrywise integral is the Bochner integral of the operator-valued function, for any norm on the finite-dimensional space of matrices. Every theorem that integrates a family states its integrability, so no integral is a junk $0$.
-- source:
--   R. Renner, Symmetry implies independence, arXiv:quant-ph/0703069v1, footnote 5, p. 3; Appendix B, pp. 6–7

import Mathlib

set_option autoImplicit false

open scoped Matrix ComplexOrder
open MeasureTheory

/-!
# Operators on a finite-dimensional Hilbert space: trace norm, densities, integrals

General operator layer of the mission *Symmetry implies independence*
(R. Renner, arXiv:quant-ph/0703069v1). A finite-dimensional complex Hilbert space is
`ℂ^J = EuclideanSpace ℂ J` for a finite index type `J` (an orthonormal basis), and an operator on it
is its matrix `Matrix J J ℂ`.

* `traceNorm X = ‖X‖₁ = tr √(X†X)`: the sum of the singular values, i.e. of the square roots of the
  eigenvalues of `X†X`. Unhalved (the paper's footnote 5, p. 3: errors are L1-distances).
* `IsDensity ρ`: positive semidefinite with trace one.
* `MatIntegrable μ F` and `matIntegral μ F = ∫ F dμ` for a family `F : T → Matrix J J ℂ` and a
  measure `μ` on `T`: integrability and the integral, entry by entry (complex Bochner integrals).
  For an integrable family this is the Bochner integral of the operator-valued function for any
  norm on the (finite-dimensional) space of matrices.
-/

noncomputable section

namespace RennerSymIndep

/-- Trace norm `‖X‖₁ = tr √(X†X)` (unhalved): the sum over the eigenvalues `λᵢ ≥ 0` of the
positive semidefinite matrix `X†X` of `√λᵢ`, i.e. the sum of the singular values of `X`. -/
def traceNorm {J : Type*} [Fintype J] [DecidableEq J] (X : Matrix J J ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- A density operator on `ℂ^J`: positive semidefinite with trace one. -/
def IsDensity {J : Type*} [Fintype J] (ρ : Matrix J J ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Integrability of an operator-valued family `F : T → Matrix J J ℂ` with respect to `μ`:
every matrix entry `τ ↦ F τ i j` is Bochner integrable. -/
def MatIntegrable {T J : Type*} [MeasurableSpace T] (μ : Measure T)
    (F : T → Matrix J J ℂ) : Prop :=
  ∀ i j, Integrable (fun τ => F τ i j) μ

/-- The integral `∫ F τ dμ(τ)` of an operator-valued family, entry by entry. -/
def matIntegral {T J : Type*} [MeasurableSpace T] (μ : Measure T)
    (F : T → Matrix J J ℂ) : Matrix J J ℂ :=
  fun i j => ∫ τ, F τ i j ∂μ

end RennerSymIndep


