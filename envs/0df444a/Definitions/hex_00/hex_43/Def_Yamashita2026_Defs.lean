-- Prove2me | Definitions.hex_00.hex_43.Def_Yamashita2026_Defs
-- name    : Yamashita2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:03:52.063204+00:00
-- url     : https://prove2.me/theorems/0043142e-9589-56eb-988b-f4c3ff716546
-- title:
--   Density matrices, expectations, variance and covariance, commutators, singular values, Schatten p-norms, ordered eigenvalues, purity, Bloch vectors and the qutrit example
-- statement:
--   Operators on C^d are d x d complex matrices. IsState rho: rho is positive semidefinite with trace 1. expect rho X = Tr(rho X). variance rho A = Re<A^2> - (Re<A>)^2 and covariance rho A B = Re<AB + BA>/2 - Re<A> Re<B> (real for Hermitian A, B). comm A B = AB - BA. singularValues X are the square roots of the eigenvalues of X^H X; schatten p X = (sum sigma_i^p)^(1/p) (real p >= 1) and schattenInf X = max sigma_i (the operator norm, p = infinity). lam A k is the (k+1)-th smallest eigenvalue of a Hermitian A counted with multiplicity (lam rho 0 = lambda_1, lam rho 1 = lambda_2), 0 if A is not Hermitian or k >= d. purity rho = Tr rho^2; pauli are sigma_x, sigma_y, sigma_z and blochVec A k = Tr(A sigma_k)/2. rho3, A0, B1 s, B2 s are the qutrit state, observable and the two families of observables of Section 3.2.
-- source:
--   H. Yamashita, K. Koshihara, A. Mayumi and G. Kimura, Separating State Dependence from Noncommutativity in Quantum Uncertainty Relations, arXiv:2611.38371 (2026), Section 1 (notation), Section 2 (Schatten norms), Section 3

import Mathlib

/-!
# Definitions for Yamashita, Koshihara, Mayumi, Kimura (2026)

"Separating State Dependence from Noncommutativity in Quantum Uncertainty Relations",
arXiv:2611.38371. Finite-dimensional quantum mechanics on `ℂ^d`, written with
`d × d` complex matrices.

* `IsState ρ`: `ρ` is a density matrix (positive semidefinite, trace one).
* `expect ρ X = Tr(ρ X)`, the expectation `⟨X⟩_ρ`.
* `variance ρ A = ⟨A²⟩_ρ - ⟨A⟩_ρ²` (real parts; real for Hermitian `A`).
* `covariance ρ A B = ½⟨AB + BA⟩_ρ - ⟨A⟩_ρ⟨B⟩_ρ` (real parts).
* `comm A B = AB - BA`.
* `singularValues X i = √(i-th eigenvalue of Xᴴ X)`.
* `schatten p X = (∑ σᵢ(X)^p)^(1/p)` for real `p` (used for `1 ≤ p < ∞`);
  `schattenInf X = max σᵢ(X)` is the operator norm (`p = ∞`).
* `lam A k`: the `(k+1)`-th smallest eigenvalue of a Hermitian `A`, counted with
  multiplicity (`lam A 0 = λ₁(A)`, `lam A 1 = λ₂(A)` in the paper's notation);
  it is `0` when `A` is not Hermitian or `k ≥ d`.
-/

namespace Yamashita2026

open Matrix
open scoped ComplexOrder

/-- `d × d` complex matrices, the operators on `ℂ^d`. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

variable {d : ℕ}

/-- A density matrix: positive semidefinite with unit trace. -/
def IsState (ρ : Mat d) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- Expectation value `⟨X⟩_ρ = Tr(ρ X)`. -/
def expect (ρ X : Mat d) : ℂ := (ρ * X).trace

/-- Variance `V_ρ(A) = ⟨A²⟩_ρ - ⟨A⟩_ρ²`. -/
noncomputable def variance (ρ A : Mat d) : ℝ :=
  (expect ρ (A * A)).re - (expect ρ A).re ^ 2

/-- Symmetric covariance `Cov_ρ(A,B) = ½⟨AB + BA⟩_ρ - ⟨A⟩_ρ⟨B⟩_ρ`. -/
noncomputable def covariance (ρ A B : Mat d) : ℝ :=
  (expect ρ (A * B + B * A)).re / 2 - (expect ρ A).re * (expect ρ B).re

/-- Commutator `[A,B] = AB - BA`. -/
def comm (A B : Mat d) : Mat d := A * B - B * A

/-- Singular values of `X`: square roots of the eigenvalues of `Xᴴ X`. -/
noncomputable def singularValues (X : Mat d) : Fin d → ℝ :=
  fun i => Real.sqrt ((isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- Schatten `p`-norm `‖X‖_p = (∑ᵢ σᵢ(X)^p)^(1/p)`, for real `p ≥ 1`. -/
noncomputable def schatten (p : ℝ) (X : Mat d) : ℝ :=
  (∑ i, singularValues X i ^ p) ^ (1 / p)

/-- Operator (spectral) norm `‖X‖_∞ = maxᵢ σᵢ(X)`. -/
noncomputable def schattenInf (X : Mat d) : ℝ :=
  ⨆ i, singularValues X i

open Classical in
/-- `lam A k`: the `(k+1)`-th smallest eigenvalue of a Hermitian matrix `A`, counted with
multiplicity (`0` if `A` is not Hermitian or `k ≥ d`). Mathlib's `eigenvalues₀` lists the
eigenvalues in nonincreasing order, so the `(k+1)`-th smallest has index `d - 1 - k`. -/
noncomputable def lam (A : Mat d) (k : ℕ) : ℝ :=
  if hA : A.IsHermitian then
    if hk : k < Fintype.card (Fin d) then
      hA.eigenvalues₀ ⟨Fintype.card (Fin d) - 1 - k, by omega⟩
    else 0
  else 0

/-- Purity `P(ρ) = Tr ρ²`. -/
noncomputable def purity (ρ : Mat d) : ℝ := (ρ * ρ).trace.re

/-- Pauli matrices `σ_x, σ_y, σ_z`. -/
def pauli : Fin 3 → Mat 2
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- Bloch vector components `a_k = ½ Tr(A σ_k)` (so `A = ½(Tr A) I + a·σ` for Hermitian `A`;
for a state, `ρ = ½(I + r·σ)` with `r = 2·blochVec ρ`). -/
noncomputable def blochVec (A : Mat 2) : Fin 3 → ℝ := fun k => ((A * pauli k).trace).re / 2

/-- Qutrit example, eq. (QutritStateAndObservableA): `ρ = diag(1/6, 1/3, 1/2)`. -/
noncomputable def rho3 : Mat 3 := !![1/6, 0, 0; 0, 1/3, 0; 0, 0, 1/2]

/-- Qutrit example: `A₀ = diag(1/3, -1/6, 0)`. -/
noncomputable def A0 : Mat 3 := !![1/3, 0, 0; 0, -1/6, 0; 0, 0, 0]

/-- Qutrit example, eq. (QutritObservableB): the real family `B_s^{(1)}`. -/
def B1 (s : ℝ) : Mat 3 := !![0, 1, (s : ℂ); 1, 0, (s : ℂ); (s : ℂ), (s : ℂ), 0]

/-- Qutrit example, eq. (QutritObservableB): the complex family `B_s^{(2)}`. -/
def B2 (s : ℝ) : Mat 3 :=
  !![0, -Complex.I, -Complex.I * s; Complex.I, 0, -Complex.I * s; Complex.I * s, Complex.I * s, 0]

end Yamashita2026


