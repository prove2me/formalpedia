-- Prove2me | Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
-- name    : SparseHamSim_TraceDist
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:54.685761+00:00
-- url     : https://prove2.me/theorems/32582d29-835a-5858-b398-6c027fef689a
-- title:
--   Operator norm, pure states and the trace distance $D(\rho,\sigma)=\tfrac12\operatorname{Tr}|\rho-\sigma|$
-- statement:
--   Operators on a finite-dimensional Hilbert space are square complex matrices $A$ indexed by a finite set $\iota$ (any dimension).
--
--   * $\|A\|$ is the **operator (spectral) norm** of $A$ acting on $\mathbb C^\iota$ with the Euclidean norm; the paper's scaled time is $\tau=\|H\|t$ (Theorem 1, p. 1).
--   * A **pure state** is a unit vector $\psi$ ($\sum_i|\psi_i|^2=1$) with density matrix $|\psi\rangle\langle\psi|=\psi\psi^\dagger$.
--   * The **trace norm** $\operatorname{Tr}|A|=\operatorname{Tr}\sqrt{A^\dagger A}$ is the sum of the singular values of $A$, and the **trace distance** is $D(\rho,\sigma)=\tfrac12\operatorname{Tr}|\rho-\sigma|$ (p. 4).
--
--   The error of a simulation $U$ of $e^{-iHt}$ (Problems 1 and 2) is the maximum over unit $\psi$ of $D(U\psi\psi^\dagger U^\dagger, e^{-iHt}\psi\psi^\dagger e^{iHt})$.
-- source:
--   Berry, Ahokas, Cleve, Sanders, Efficient quantum algorithms for simulating sparse Hamiltonians, arXiv:quant-ph/0508139v2, Problem 1, p. 1; Theorem 1, p. 1; p. 4

import Mathlib

/-!
# Operator norm, pure states and the trace distance

Berry, Ahokas, Cleve, Sanders, *Efficient quantum algorithms for simulating sparse
Hamiltonians*, arXiv:quant-ph/0508139v2: Problem 1 (p. 1), `τ = ‖H‖t` (Theorem 1, p. 1) and the
trace distance `D` (p. 4).

* Operators on a finite-dimensional Hilbert space are square complex matrices indexed by a finite
  type `ι` (any dimension, `ι` may be empty).
* `opNorm A` is the operator (spectral) norm of `A` acting on the Euclidean space `ℂ^ι`.
* A pure state is a unit vector `ψ : ι → ℂ` (`∑ᵢ |ψᵢ|² = 1`), with density matrix `ψψ†`.
* `traceNorm A = Tr |A| = Tr √(A†A)` is the sum of the singular values of `A`, and
  `traceDist ρ σ = ½ Tr|ρ − σ|` (p. 4).
-/

namespace SparseHamSim

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator (spectral) norm `‖A‖` of a square matrix acting on `ℂ^ι` with the Euclidean
norm (`τ = ‖H‖t`, Theorem 1, p. 1). -/
noncomputable def opNorm (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖

/-- `ψ` is a unit vector: `⟨ψ, ψ⟩ = ∑ᵢ conj(ψᵢ) ψᵢ = 1`. -/
def IsUnitVec (ψ : ι → ℂ) : Prop := star ψ ⬝ᵥ ψ = 1

/-- The density matrix `|ψ⟩⟨ψ|` of a vector: entry `(a, b)` is `ψ a · conj (ψ b)`. -/
def pureState (ψ : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec ψ (star ψ)

/-- The trace norm `Tr |A| = Tr √(A†A)`: the sum of the singular values of `A`, i.e. of the
square roots of the eigenvalues of the positive semidefinite matrix `A†A`. -/
noncomputable def traceNorm (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- The trace distance `D(ρ, σ) = ½ Tr |ρ − σ|` (p. 4). -/
noncomputable def traceDist (ρ σ : Matrix ι ι ℂ) : ℝ := traceNorm (ρ - σ) / 2

end SparseHamSim


