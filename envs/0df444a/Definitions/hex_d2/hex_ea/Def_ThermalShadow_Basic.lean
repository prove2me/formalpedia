-- Prove2me | Definitions.hex_d2.hex_ea.Def_ThermalShadow_Basic
-- name    : ThermalShadow_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:55.688502+00:00
-- url     : https://prove2.me/theorems/d2ea3c6a-76c8-58ea-8d20-da209c77f250
-- title:
--   Operator norm, density matrices, Gibbs state $\rho_\beta=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$, trace norm and total variation distance
-- statement:
--   Operators on a finite-dimensional Hilbert space are complex square matrices indexed by a finite set $\iota$; an $n$-qubit system is $\iota=\{0,1\}^n$.
--
--   * $\|A\|$ is the operator (spectral) norm of $A$ on $\mathbb C^\iota$ with the Euclidean norm.
--   * A density matrix is positive semidefinite with trace $1$; a full-rank state is positive definite with trace $1$.
--   * $\langle A\rangle_\rho=\operatorname{Re}\operatorname{Tr}[\rho A]$.
--   * The Gibbs state of a Hamiltonian $H$ at inverse temperature $\beta$ is $\rho_\beta=e^{-\beta H}/\operatorname{Tr}[e^{-\beta H}]$ (p. 4); $e^X$ is the matrix exponential.
--   * $\|A\|_1=\operatorname{Tr}\sqrt{A^\dagger A}$ is the trace norm (sum of singular values).
--   * $d_{TV}(p,q)=\tfrac12\sum_i|p_i-q_i|$ is the total variation distance, defined for arbitrary real vectors (Corollary 3 applies it to $q\in[0,1]^m$).
--
--   **Formalization Note** The real part in $\langle A\rangle_\rho$ changes nothing for Hermitian $\rho, A$. If $\iota$ is empty the trace of $e^{-\beta H}$ is $0$ and the Gibbs state is the zero matrix; the theorems that use it on a general $\iota$ assume $\iota$ nonempty where it matters.
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Section 1.2, p. 4; pp. 4–24

import Mathlib

/-!
# Operator norm, density matrices, Gibbs states, trace norm and total variation distance

Chen, Gilyén, *Efficiently estimating quantum thermal properties from exponentially fewer
samples*, arXiv:2603.16845v2: problem setup (Section 1.2, p. 4) and the norms used throughout
(pp. 4–24).

Operators on a finite-dimensional Hilbert space are square complex matrices indexed by a finite
type `ι` (an `n`-qubit system is `ι = Fin n → Bool`, of dimension `2^n`).

* `opNorm A` is the operator (spectral) norm `‖A‖` of `A` acting on the Euclidean space `ℂ^ι`.
* `IsDensity ρ`: `ρ` is positive semidefinite with trace `1`; `IsFullRank ρ`: in addition `ρ` is
  positive definite (a full-rank state).
* `expect ρ A = Re Tr[ρA]`, the expectation `⟨A⟩_ρ` (real for Hermitian `A`).
* `gibbs β H = e^{−βH} / Tr[e^{−βH}]`, the Gibbs state (p. 4).
* `traceNorm A = ‖A‖₁ = Tr √(A†A)` (sum of singular values); trace distance is `½‖ρ − σ‖₁`.
* `tvDist p q = ½ ∑ᵢ |pᵢ − qᵢ|`, the total variation distance, defined for arbitrary real vectors
  (Corollary 3 applies it to `q ∈ [0,1]^m`).
-/

namespace ThermalShadow

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator (spectral) norm `‖A‖` of a square matrix acting on `ℂ^ι` with the Euclidean
norm. -/
noncomputable def opNorm (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖

/-- A density matrix (quantum state): positive semidefinite with unit trace. -/
def IsDensity (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A full-rank quantum state: positive definite with unit trace. -/
def IsFullRank (ρ : Matrix ι ι ℂ) : Prop := ρ.PosDef ∧ ρ.trace = 1

/-- The expectation value `⟨A⟩_ρ = Tr[ρA]` (its real part; it is real when `ρ` and `A` are
Hermitian). -/
noncomputable def expect (ρ A : Matrix ι ι ℂ) : ℝ := (Matrix.trace (ρ * A)).re

/-- The matrix exponential `e^{X}` (power series). -/
noncomputable def mexp {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) :
    Matrix κ κ ℂ :=
  NormedSpace.exp X

/-- The Gibbs state `ρ_β = e^{−βH} / Tr[e^{−βH}]` of a Hamiltonian `H` at inverse temperature `β`
(p. 4). -/
noncomputable def gibbs (β : ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Matrix.trace (mexp ((-(β : ℂ)) • H)))⁻¹ • mexp ((-(β : ℂ)) • H)

/-- The trace norm `‖A‖₁ = Tr √(A†A)`: the sum of the singular values of `A`. -/
noncomputable def traceNorm (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- The total variation distance `d_TV(p, q) = ½ ∑ᵢ |pᵢ − qᵢ|` of two real vectors (probability
vectors, or `q ∈ [0,1]^m` in Corollary 3). -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (∑ a, |p a - q a|) / 2

end ThermalShadow


