-- Prove2me | Definitions.hex_b5.hex_78.Def_KeylQIT_Channels_IsDensityOperator
-- name    : KeylQIT_Channels_IsDensityOperator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:46.967171+00:00
-- url     : https://prove2.me/theorems/b5780907-f04d-58b7-acc2-a04d4c4a185d
-- title:
--   Density operators and the pure-state projector $|\Psi\rangle\langle\Psi|$
-- statement:
--   A **density operator** on $H=\mathbb C^n$ is a positive semidefinite $n\times n$ matrix $\rho$ with $\operatorname{tr}\rho=1$; these are the states of the quantum system $B(H)$ (p. 13). For a vector $\Psi\in\mathbb C^n$, $|\Psi\rangle\langle\Psi|$ is the matrix with entries $\Psi_i\overline{\Psi_j}$; for a unit vector ($\langle\Psi,\Psi\rangle=1$) it is the pure state given by $\Psi$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsection 2.1.2 and Equations (2.1)–(2.2), pp. 12–13

import Mathlib

open scoped Matrix ComplexOrder

namespace KeylQIT.Channels

/-- **Density operator** (state of the quantum system `B(H)`), Keyl, arXiv:quant-ph/0202122v1,
Subsection 2.1.2, p. 13: a positive operator `ρ ∈ B(H)` with `tr ρ = 1`, `H = ℂ^n`. -/
def IsDensityOperator {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The one-dimensional operator `|Ψ⟩⟨Ψ|` of a vector `Ψ ∈ ℂ^n`: entries `Ψ_i conj(Ψ_j)`.
For a unit vector `Ψ` (`⟨Ψ, Ψ⟩ = star Ψ ⬝ᵥ Ψ = 1`) this is the pure state given by `Ψ`. -/
def ketbra {n : Type} (Ψ : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec Ψ (star Ψ)

end KeylQIT.Channels


