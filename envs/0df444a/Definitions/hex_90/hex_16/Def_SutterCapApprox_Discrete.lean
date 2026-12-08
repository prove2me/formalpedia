-- Prove2me | Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
-- name    : SutterCapApprox_Discrete
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:14.704038+00:00
-- url     : https://prove2.me/theorems/90167b5c-9353-5706-bb1c-f6ae9aae133a
-- title:
--   Discrete-input cq channel: $I(p,\rho)$, $C_{cq,S}(W)$, programs (4)-(5), $F$, $\nabla F$, $G$, $P_\beta$, $G_\nu$, $p_\nu(\lambda)$, $\nabla G_\nu$, $\gamma$
-- statement:
--   Section 2 (pp. 3-6). A cq channel with input alphabet $\{1,\dots,N\}$ and output dimension $M$ is a family of density matrices $\rho_1,\dots,\rho_N$; $s\in\mathbb R^N$ is the cost and $S$ the budget. Entropies are in bits.
--
--   - $\gamma=\min_x\min\operatorname{spec}\rho_x$ (Assumption 2.4).
--   - $I(p,\rho)=H(\sum_ip_i\rho_i)-\sum_ip_iH(\rho_i)$ and $C_{cq,S}(W)=\max\{I(p,\rho):p\in\Delta_N,\langle p,s\rangle\le S\}$ (2).
--   - The optimal values of (4) ($\max H(\sigma)-\sum_ip_iH(\rho_i)$ over $p\in\Delta_N$, $\sigma=\sum_ip_i\rho_i\in D(H)$) and (5) (the same with $\langle p,s\rangle=S$).
--   - $F(\lambda)=\max_{\sigma\in D(H)}H(\sigma)-\operatorname{tr}\sigma\lambda=\log\operatorname{tr}2^{-\lambda}$ ((7), (9)) and $\nabla F(\lambda)=-2^{-\lambda}/\operatorname{tr}2^{-\lambda}$ (10).
--   - $G(\lambda)=\max\{\sum_ip_i(-H(\rho_i)+\operatorname{tr}\rho_i\lambda):\langle p,s\rangle=S,p\in\Delta_N\}$ (7).
--   - The optimal value of $P_\beta$: $\max H(\sigma)-\sum_ip_iH(\rho_i)-\beta\varepsilon$ s.t. $\|\sum_ip_i\rho_i-\sigma\|_{op}\le\varepsilon$, $\langle p,s\rangle=S$, $p\in\Delta_N$, $\sigma\in D(H)$, $\varepsilon\ge0$ (Appendix B).
--   - $G_\nu(\lambda)=\max\{\langle p,b(\lambda)\rangle-\langle p,a\rangle+\nu H(p)-\nu\log N:\langle p,s\rangle=S,p\in\Delta_N\}$ with $a_i=H(\rho_i)$, $b_i(\lambda)=\operatorname{tr}\rho_i\lambda$ (11); $p_\nu(\lambda)$ its maximizer (12) and $\nabla G_\nu(\lambda)=\sum_i\rho_i^\dagger p_\nu(\lambda)_i$ (Proposition 2.9).
--
--   **Formalization Note** Primal optimal values that can be infeasible are $\mathrm{EReal}$ suprema ($-\infty$ on an empty feasible set). $G$ and $G_\nu$ are real suprema over $\{p\in\Delta_N:\langle p,s\rangle=S\}$; every statement using them assumes this set is nonempty, and the objectives are bounded on the simplex. $F$ is given by its closed form (9). $p_\nu(\lambda)$ is chosen among the maximizers (Proposition 2.9 states there is exactly one).
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Section 2, pp. 3-6, (1)-(12); Assumption 2.4, p. 5; Appendix B, p. 26

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic

set_option autoImplicit false

/-!
# The discrete-input cq channel, its dual and the smoothed dual (Section 2)

D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, *Efficient Approximation of Quantum
Channel Capacities*, arXiv:1407.8202v1, Section 2, pp. 3-6, (1)-(12), Assumption 2.4, and
Appendix B, p. 26.

A cq channel with input alphabet `{1, …, N}` (here `Fin N`) and output dimension `M` is a family
`ρ : Fin N → Matrix (Fin M) (Fin M) ℂ` of density matrices; `s : Fin N → ℝ` is the cost vector
and `S` the budget. Entropies are in bits (`ShadowTomography.QuantumLB.vnEntropy`).

Optimal values of primal programs that may be infeasible are `EReal` suprema (`⊥` on an empty
feasible set). The dual functions `G`, `G_ν` are real suprema over the feasible set
`{p ∈ Δ_N : ⟨p, s⟩ = S}`; every statement using them assumes that set is nonempty, and the
objective is bounded on the simplex.
-/

noncomputable section

namespace SutterCapApprox

open Matrix
open ShadowTomography.QuantumLB (vnEntropy)

variable {N M : ℕ}

/-- Assumption 2.4 (p. 5): `γ := min_{x ∈ X} min spec(ρ_x)`. -/
def gammaMin (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ⨅ i, minEig (ρ i)

/-- The Holevo quantity `I(p, ρ) = H(∑ᵢ pᵢ ρᵢ) − ∑ᵢ pᵢ H(ρᵢ)` in bits ((2), p. 3). -/
def holevoI (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (p : Fin N → ℝ) : ℝ :=
  vnEntropy (∑ i, (p i : ℂ) • ρ i) - ∑ i, p i * vnEntropy (ρ i)

/-- The inputs `p ∈ Δ_N` with `⟨p, s⟩ ≤ S` ((1)-(2), p. 3). -/
def feasLe (s : Fin N → ℝ) (S : ℝ) : Set (Fin N → ℝ) :=
  {p | p ∈ stdSimplex ℝ (Fin N) ∧ ∑ i, p i * s i ≤ S}

/-- The inputs `p ∈ Δ_N` with `⟨p, s⟩ = S` ((5), (7), (11)). -/
def feasEq (s : Fin N → ℝ) (S : ℝ) : Set (Fin N → ℝ) :=
  {p | p ∈ stdSimplex ℝ (Fin N) ∧ ∑ i, p i * s i = S}

/-- The capacity `C_cq,S(W) = max {I(p, ρ) : p ∈ Δ_N, ⟨p, s⟩ ≤ S}` ((2), p. 3), the optimal value
as an `EReal` supremum (`⊥` if no input meets the budget). -/
def capDisc (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S : ℝ) : EReal :=
  ⨆ (p : Fin N → ℝ) (_ : p ∈ feasLe s S), ((holevoI ρ p : ℝ) : EReal)

/-- The optimal value of program (4) (p. 4): `max H(σ) − ∑ᵢ pᵢ H(ρᵢ)` over `p ∈ Δ_N`,
`σ ∈ D(H)` with `σ = ∑ᵢ pᵢ ρᵢ`. -/
def prog4 (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) : EReal :=
  ⨆ (p : Fin N → ℝ) (_ : p ∈ stdSimplex ℝ (Fin N)) (σ : Matrix (Fin M) (Fin M) ℂ)
    (_ : σ = ∑ i, (p i : ℂ) • ρ i ∧ SuperaddPerm.IsDensity σ),
    ((vnEntropy σ - ∑ i, p i * vnEntropy (ρ i) : ℝ) : EReal)

/-- The optimal value of program (5) (p. 4): as (4) with the extra constraint `⟨p, s⟩ = S`. -/
def prog5 (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S : ℝ) : EReal :=
  ⨆ (p : Fin N → ℝ) (_ : p ∈ feasEq s S) (σ : Matrix (Fin M) (Fin M) ℂ)
    (_ : σ = ∑ i, (p i : ℂ) • ρ i ∧ SuperaddPerm.IsDensity σ),
    ((vnEntropy σ - ∑ i, p i * vnEntropy (ρ i) : ℝ) : EReal)

/-- `F(λ) = max_{σ ∈ D(H)} H(σ) − tr σλ = log tr 2^{−λ}` ((7), (9), p. 4), by its closed form (9). -/
def Fdual (lam : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Real.logb 2 (pow2neg lam).trace.re

/-- `∇F(λ) = −2^{−λ} / tr 2^{−λ}` ((10), p. 4). -/
def gradF (lam : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  -(((pow2neg lam).trace.re)⁻¹ • pow2neg lam)

/-- `G(λ) = max {∑ᵢ pᵢ (−H(ρᵢ) + tr ρᵢλ) : ⟨p, s⟩ = S, p ∈ Δ_N}` ((7), p. 4). -/
def Gdual (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  sSup ((fun p : Fin N → ℝ => ∑ i, p i * (-vnEntropy (ρ i) + (ρ i * lam).trace.re)) ''
    feasEq s S)

/-- The optimal value of `P_β` (Appendix B, p. 26): `max H(σ) − ∑ᵢ pᵢ H(ρᵢ) − βε` over
`⟨p, s⟩ = S`, `p ∈ Δ_N`, `σ ∈ D(H)`, `ε ≥ 0` with `‖∑ᵢ pᵢ ρᵢ − σ‖_op ≤ ε`. -/
def primalBeta (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S β : ℝ) : EReal :=
  ⨆ (p : Fin N → ℝ) (_ : p ∈ feasEq s S) (σ : Matrix (Fin M) (Fin M) ℂ)
    (_ : SuperaddPerm.IsDensity σ) (ε : ℝ)
    (_ : 0 ≤ ε ∧ SuperaddPerm.opNorm (∑ i, (p i : ℂ) • ρ i - σ) ≤ ε),
    ((vnEntropy σ - ∑ i, p i * vnEntropy (ρ i) - β * ε : ℝ) : EReal)

/-- The objective of the smoothed dual (11) (p. 5):
`⟨p, b(λ)⟩ − ⟨p, a⟩ + ν H(p) − ν log N` with `aᵢ = H(ρᵢ)`, `bᵢ(λ) = tr ρᵢλ`. -/
def smoothObj (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (ν : ℝ) (lam : Matrix (Fin M) (Fin M) ℂ)
    (p : Fin N → ℝ) : ℝ :=
  ∑ i, p i * (ρ i * lam).trace.re - ∑ i, p i * vnEntropy (ρ i) + ν * shannonEnt p
    - ν * Real.logb 2 N

/-- The smoothed dual function `G_ν(λ)` ((11), p. 5): the maximum of `smoothObj` over
`{p ∈ Δ_N : ⟨p, s⟩ = S}`. -/
def Gnu (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  sSup (smoothObj ρ ν lam '' feasEq s S)

/-- `p` is a maximizer in (11): `p` is feasible and attains `G_ν(λ)`. -/
def IsSmoothMaximizer (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (p : Fin N → ℝ) : Prop :=
  p ∈ feasEq s S ∧ ∀ q ∈ feasEq s S, smoothObj ρ ν lam q ≤ smoothObj ρ ν lam p

/-- The optimizer `p_ν(λ)` of (11) ((12), p. 6), chosen among the maximizers (Proposition 2.9
shows there is exactly one when the feasible set is nonempty and `ν > 0`). -/
def pnu (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : Fin N → ℝ :=
  Classical.epsilon (IsSmoothMaximizer ρ s S ν lam)

/-- `∇G_ν(λ) = ∑ᵢ ρᵢ† p_ν(λ)ᵢ` (Proposition 2.9, p. 6; `ρᵢ† = ρᵢ` for density matrices). -/
def gradGnu (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (s : Fin N → ℝ) (S ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ∑ i, (pnu ρ s S ν lam i : ℂ) • ρ i

end SutterCapApprox


