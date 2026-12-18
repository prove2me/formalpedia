-- Prove2me | Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
-- name    : UnanimousConsent_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:14.014721+00:00
-- url     : https://prove2.me/theorems/e2589c55-f93e-5a3c-84b0-7784dc823383
-- title:
--   The baseline model: state space Θ = [−1, 1], environments (G, Λ, F, u, v) and their standing assumptions (Section 2)
-- statement:
--   **Model** (Section 2, p. 6). The state is $\theta\in\Theta=[-1,1]$, drawn from a continuous distribution $G$ with a density. If the project is not launched both players get $0$; if it is launched the principal gets $u(\theta)$ and a type-$\lambda$ agent gets $v(\theta,\lambda)$, where the type $\lambda\in\Lambda\subseteq\mathbb R$ is the agent's private information, drawn from $F$ independently of $\theta$. An **environment** collects $(G,\Lambda,F,u,v)$.
--
--   The **standing assumptions**: $G$ is a probability measure with $G(\mathbb R\setminus\Theta)=0$ and $G\ll$ Lebesgue (footnote 11: atomless); $\Lambda$ is Borel and $F$ is a probability measure with $F(\mathbb R\setminus\Lambda)=0$; $u$ is bounded on $\Theta$ and $\inf_\Theta u<0<\sup_\Theta u$; $v$ is bounded on $\Theta\times\Lambda$, strictly increasing in $\lambda$ on $\Lambda$, and $\inf_\theta v(\theta,\lambda)<0<\sup_\theta v(\theta,\lambda)$ for every $\lambda\in\Lambda$; $u$ and $v$ are measurable.
--
--   Also: the prior mean $E[\theta]=\int\theta\,dG$; the Section 4 normalization $u(\theta)=\theta$ on $\Theta$; the Section 5 special case $u(\theta)=\theta$, $v(\theta,\lambda)=\lambda-\theta$, $\lambda>0$ (p. 18); and Definition 4 (ex-ante optimistic: $\lambda\ge E[\theta]$).
--
--   **Formalization Note.** For a function bounded on $\Theta$, $\inf_\Theta u<0<\sup_\Theta u$ is written as the existence of a state with $u<0$ and one with $u>0$. Payoffs are functions on $\mathbb R$ (resp. $\mathbb R^2$); only their values on $\Theta$ (resp. $\Theta\times\Lambda$) matter. Measurability of $u,v$ is implicit in the paper.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section 2, p. 6 (PDF 7); Section 4, p. 16; Section 5 and Definition 4, p. 18

import Mathlib

open MeasureTheory Set

namespace UnanimousConsent

/-- The state space `Θ = [−1, 1]` (Li and Xu, *Learning and Communication Towards Unanimous
Consent*, arXiv:2405.18521v3, Section 2, p. 6). -/
def stateSpace : Set ℝ := Icc (-1) 1

/-- An environment of the baseline model (Section 2, p. 6): the prior `G` of the state, the type
space `Λ`, the type distribution `F`, the principal's payoff `u(θ)` and the agent's payoff
`v(θ, λ)` from a launched project. Both payoffs are `0` when the project is not launched.
States and types are real numbers; `v θ l` is `v(θ, λ)` at `λ = l`. -/
structure Env where
  /-- the prior distribution `G` of the state `θ` -/
  G : Measure ℝ
  /-- the agent's type space `Λ ⊆ ℝ` -/
  Λ : Set ℝ
  /-- the distribution `F` of the agent's type, independent of `θ` -/
  F : Measure ℝ
  /-- the principal's payoff `u(θ)` -/
  u : ℝ → ℝ
  /-- the agent's payoff `v(θ, λ)` -/
  v : ℝ → ℝ → ℝ

/-- The standing assumptions of Section 2 (p. 6) on an environment:

* `G` is a probability distribution on `Θ = [−1, 1]` with a density (footnote 11: atomless);
* `F` is a probability distribution on the (Borel) type space `Λ`;
* `u` is bounded on `Θ` and `inf_Θ u < 0 < sup_Θ u`;
* `v` is bounded on `Θ × Λ`, strictly increasing in `λ` on `Λ` for every state, and
  `inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ)` for every type `λ ∈ Λ`;
* `u` and `v` are measurable (implicit in the paper: the expectations must be defined).

**Formalization Note.** For a function bounded on `Θ`, `inf_Θ u < 0 < sup_Θ u` is the existence
of a state with `u < 0` and a state with `u > 0`; this is how it is written. Payoffs are functions
on `ℝ` (resp. `ℝ × ℝ`); only their values on `Θ` (resp. `Θ × Λ`) enter any statement. -/
structure Env.Standing (E : Env) : Prop where
  G_prob : IsProbabilityMeasure E.G
  G_supp : E.G stateSpaceᶜ = 0
  G_density : E.G ≪ volume
  Λ_meas : MeasurableSet E.Λ
  F_prob : IsProbabilityMeasure E.F
  F_supp : E.F E.Λᶜ = 0
  u_meas : Measurable E.u
  u_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |E.u θ| ≤ C
  u_neg : ∃ θ ∈ stateSpace, E.u θ < 0
  u_pos : ∃ θ ∈ stateSpace, 0 < E.u θ
  v_meas : Measurable (Function.uncurry E.v)
  v_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, ∀ l ∈ E.Λ, |E.v θ l| ≤ C
  v_strictMono : ∀ θ ∈ stateSpace, StrictMonoOn (fun l => E.v θ l) E.Λ
  v_neg : ∀ l ∈ E.Λ, ∃ θ ∈ stateSpace, E.v θ l < 0
  v_pos : ∀ l ∈ E.Λ, ∃ θ ∈ stateSpace, 0 < E.v θ l

/-- The prior mean `E[θ] = ∫ θ dG(θ)`. -/
noncomputable def priorMean (G : Measure ℝ) : ℝ := ∫ θ, θ ∂G

/-- The special case of Section 4 (p. 16): the principal's payoff is normalized to
`u(θ) = θ` on `Θ`. -/
def Env.UIsState (E : Env) : Prop := ∀ θ ∈ stateSpace, E.u θ = θ

/-- The special case of Section 5 (p. 18): `u(θ) = θ`, `v(θ, λ) = λ − θ` and `λ > 0`.
Together with the standing sign condition on `v` this gives `Λ ⊆ (0, 1)`. -/
def Env.IsSec5 (E : Env) : Prop :=
  E.UIsState ∧ (∀ θ ∈ stateSpace, ∀ l ∈ E.Λ, E.v θ l = l - θ) ∧ ∀ l ∈ E.Λ, 0 < l

/-- Definition 4 (p. 18): in the Section 5 case a type `λ` is ex-ante optimistic if
`λ ≥ E[θ]` (and ex-ante pessimistic if `λ < E[θ]`). -/
def IsExAnteOptimistic (G : Measure ℝ) (l : ℝ) : Prop := priorMean G ≤ l

end UnanimousConsent


