-- Prove2me | Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential
-- name    : InfoPotentialQIC_Potential
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:39.395673+00:00
-- url     : https://prove2.me/theorems/ffd903c9-7961-5118-932f-2b707b512f44
-- title:
--   The resolvent integrand $F_u(\rho,\sigma)$ (eq. (1)), the objective $L^{(u)}_{\rho,\sigma}$ and the information potential $V(\omega,T,K)$
-- statement:
--   For positive semidefinite $\rho,\sigma$ on one space with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ and $u>0$, let $M_u$ be the solution, among operators on $\operatorname{supp}\sigma$, of
--   $$\rho M+uM\sigma=\rho-\sigma,$$
--   extended by zero on the orthogonal complement of $\operatorname{supp}\sigma$, and set (eq. (1))
--   $$F_u(\rho,\sigma)=\langle\rho-\sigma,M_u\rangle=\operatorname{Re}\operatorname{Tr}\big((\rho-\sigma)^\dagger M_u\big).$$
--   The objective of Lemma 3.2 is $L^{(u)}_{\rho,\sigma}(M)=2\operatorname{Re}\operatorname{Tr}(M^\dagger(\rho-\sigma))-\operatorname{Tr}(\rho MM^\dagger)-u\operatorname{Tr}(\sigma M^\dagger M)$.
--
--   **Definition 3.1 (information potential).** For a fixed positive definite density operator $\alpha_T$ and a state $\omega_{TK}$,
--   $$V(\omega,T,K)=\int_1^2F_u(\omega_{TK},\alpha_T\otimes\omega_K)\,du,\qquad \omega_K=\operatorname{Tr}_T\omega_{TK}.$$
--
--   **Formalization Note** An operator "on $\operatorname{supp}\sigma$, extended by zero" is a matrix with $M=P_\sigma MP_\sigma$, and the equation on $\operatorname{supp}\sigma$ is its compression $P_\sigma(\rho M+uM\sigma)P_\sigma=P_\sigma(\rho-\sigma)P_\sigma$; it has exactly one solution for positive semidefinite $\rho,\sigma$ and $u>0$, and when $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ it is $\rho M+uM\sigma=\rho-\sigma$ itself. $F_u$ is defined from this equation (not as the maximum of $L^{(u)}$). The integral is the interval integral in $u$; the integrand is continuous in $u$.
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, eq. (1) and Definition 3.1, p. 10; Lemma 3.2, p. 11

import Mathlib
import Definitions.hex_94.hex_46.Def_InfoPotentialQIC_Quantum

/-!
# The resolvent integrand `F_u(ρ, σ)` (eq. (1)), its variational objective `L^{(u)}_{ρ,σ}` and the
information potential `V(ω, T, K)` (Definition 3.1)

Yao and Zhou, arXiv:2609.39328v2, Section 3.1, eq. (1) and Definition 3.1 (p. 10), and the
objective of Lemma 3.2 (p. 11).

`F_u(ρ, σ) = ⟨ρ − σ, M⟩` where `M` is the solution on `supp σ` of `ρ M + u M σ = ρ − σ`, extended by
zero on the orthogonal complement of `supp σ`. In Lean, an operator "on `supp σ`, extended by zero"
is a matrix `M` with `M = P M P` (`P` the support projection of `σ`), and the equation on `supp σ` is
its compression `P (ρ M + u M σ) P = P (ρ − σ) P`; when `supp ρ ⊆ supp σ` (the standing hypothesis
of eq. (1)) the compression is the equation `ρ M + u M σ = ρ − σ` itself. For positive semidefinite
`ρ, σ` and `u > 0` this equation has exactly one solution on `supp σ`; `F_u` is defined from it,
not as a maximum.
-/

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

noncomputable section

namespace InfoPotentialQIC

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `M` solves eq. (1) on `supp σ`: `M` lives on `supp σ` (`M = P M P`) and
`P (ρ M + u M σ) P = P (ρ − σ) P`, with `P` the support projection of `σ`. -/
def IsFuSolution (u : ℝ) (ρ σ M : Matrix ι ι ℂ) : Prop :=
  M = suppProj σ * M * suppProj σ ∧
    suppProj σ * (ρ * M + (u : ℂ) • (M * σ)) * suppProj σ = suppProj σ * (ρ - σ) * suppProj σ

/-- The solution `M_u` of eq. (1) on `supp σ`, extended by zero (it exists and is unique for
positive semidefinite `ρ, σ` and `u > 0`; outside that range the value is an arbitrary solution, or
`0` if there is none). -/
def fuSolution (u : ℝ) (ρ σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  open Classical in
  if h : ∃ M, IsFuSolution u ρ σ M then h.choose else 0

/-- The resolvent integrand, eq. (1): `F_u(ρ, σ) = ⟨ρ − σ, M_u⟩ = Re Tr((ρ − σ)† M_u)`. -/
def Fu (u : ℝ) (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace ((ρ - σ)ᴴ * fuSolution u ρ σ)).re

/-- The variational objective of Lemma 3.2:
`L^{(u)}_{ρ,σ}(M) = 2 Re Tr(M†(ρ − σ)) − Tr(ρ M M†) − u Tr(σ M† M)`. -/
def Lvar (u : ℝ) (ρ σ M : Matrix ι ι ℂ) : ℝ :=
  2 * (Matrix.trace (Mᴴ * (ρ - σ))).re - (Matrix.trace (ρ * M * Mᴴ)).re
    - u * (Matrix.trace (σ * Mᴴ * M)).re

/-- Information potential, Definition 3.1: for a fixed reference `α` on `T` and a state `ω` on
`T ⊗ K`, `V(ω, T, K) = ∫_1^2 F_u(ω_{TK}, α_T ⊗ ω_K) du` with `ω_K = Tr_T ω_{TK}`. -/
def infoPotential {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    (α : Matrix T T ℂ) (ω : Matrix (T × K) (T × K) ℂ) : ℝ :=
  ∫ u in (1 : ℝ)..2, Fu u ω (α ⊗ₖ ptraceL ω)

end InfoPotentialQIC


