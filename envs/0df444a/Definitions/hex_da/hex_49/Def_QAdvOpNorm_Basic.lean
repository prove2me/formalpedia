-- Prove2me | Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
-- name    : QAdvOpNorm_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:51.18648+00:00
-- url     : https://prove2.me/theorems/da49fc6a-98ab-5cca-b976-e35d0f959fd5
-- title:
--   Vectors, operators, density matrices, operator norm and orthogonal projections on finite registers
-- statement:
--   Registers are finite sets; a vector on register $\iota$ is $v:\iota\to\mathbb C$, an operator a complex $\iota\times\iota$ matrix, and $R_1\otimes R_2$ is indexed by $R_1\times R_2$.
--
--   - unit vectors ($\sum_i|v_i|^2=1$), $\|v\|^2$, the expectation $\langle\psi|X|\psi\rangle$, density matrices (PSD, trace 1), unitary matrices;
--   - the operator norm $\|X\|_{op}$ (operator 2-norm on Euclidean $\mathbb C^\iota$) and the matrix of the orthogonal projection onto a subspace;
--   - $X\otimes I_R$, basis vectors $|i\rangle$, $\omega_m^k=e^{2\pi ik/m}$ and the uniform amplitude $|\iota|^{-1/2}$.
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, §2, p. 9; §3.3, p. 15

import Mathlib

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

/-!
Linear-algebra conventions for *An Operator-Norm Approach to Security with Quantum Advice*
(Hhan, Jo, Liu, arXiv:2609.37467v1, §2, p. 9; §3.3, p. 15).

Registers are finite types; a vector on register `ι` is a function `ι → ℂ`, an operator is a
complex matrix `Matrix ι ι ℂ`, and a composite register `R₁ ⊗ R₂` is indexed by `R₁ × R₂`.
-/

namespace QAdvOpNorm

/-- A unit vector of `ℂ^ι`: `Σ_i |v_i|² = 1`. -/
def IsUnitVec {ι : Type*} [Fintype ι] (v : ι → ℂ) : Prop :=
  ∑ i, Complex.normSq (v i) = 1

/-- The squared Euclidean norm `‖v‖² = Σ_i |v_i|²`. -/
def normSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)

/-- The expectation `⟨ψ| X |ψ⟩ = Σ_{i,j} conj(ψ_i) X_{ij} ψ_j` (a complex number; real for
Hermitian `X`). -/
def expect {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℂ :=
  star ψ ⬝ᵥ X *ᵥ ψ

/-- A density matrix (quantum state) on `ℂ^ι`: positive semidefinite with trace `1`. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A unitary matrix: `U† U = 1` (equivalently `U U† = 1` for square matrices). -/
def IsUnitaryMat {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup ι ℂ

/-- The operator norm `‖X‖_op` (the operator 2-norm of `X` acting on the Euclidean space `ℂ^ι`). -/
noncomputable def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X‖

/-- The matrix of the orthogonal projection onto a subspace `K` of `ℂ^ι`. -/
noncomputable def projMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) : Matrix ι ι ℂ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm K.starProjection

/-- `X ⊗ I_R`: the operator `X` on the first factor of `ι × R`, identity on `R`. -/
def tensorId {ι : Type*} (R : Type*) [DecidableEq R] (X : Matrix ι ι ℂ) :
    Matrix (ι × R) (ι × R) ℂ :=
  Matrix.kroneckerMap (· * ·) X (1 : Matrix R R ℂ)

/-- The basis vector `|i⟩` of `ℂ^ι`. -/
def ket {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℂ :=
  fun j => if j = i then 1 else 0

/-- The primitive `m`-th root of unity raised to the power `k`: `ω_m^k = e^{2πik/m}`. -/
noncomputable def omega (m k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))

/-- The amplitude `|ι|^{−1/2}` of the uniform superposition over `ι`. -/
noncomputable def unifAmp (ι : Type) [Fintype ι] : ℂ :=
  ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℂ)

end QAdvOpNorm


