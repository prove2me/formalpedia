-- Prove2me | Definitions.hex_f0.hex_36.Def_UnanimousConsent_RichAction
-- name    : UnanimousConsent_RichAction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:54.584667+00:00
-- url     : https://prove2.me/theorems/f0366823-577f-5846-8b82-d654540d1621
-- title:
--   The richer action space model of Section 6.1: actions A ⊆ [0, ∞), payoffs u(θ)·a and ṽ(θ, λ, a), optimal actions a*(µ, λ)
-- statement:
--   **Richer action space** (Section 6.1, pp. 22-23). After a proposal the agent chooses $a\in A\subseteq[0,\infty)$, $0\in A$ (rejection). The principal gets $\tilde u(\theta,a)=u(\theta)\,a$; a type-$\lambda$ agent gets $\tilde v(\theta,\lambda,a)$ with $\tilde v(\theta,\lambda,0)=0$, (i) strictly increasing and linear in $\theta$, (ii) supermodular in $(\theta,a)$. $a^*(\mu,\lambda)$ is a type-$\lambda$ agent's optimal action at posterior mean $\mu$, weakly increasing in $\mu$. $G,\Lambda,F,u$ satisfy the baseline assumptions.
--
--   After a proposal accompanied by $\psi$, the expected action is $\alpha(\psi)=E_\lambda[a^*(\mu(\psi),\lambda)]$, $\mu(\psi)=\int\theta\,d\psi$; trustworthiness and value are those of Definition 1 with $q$ replaced by $\alpha$ (off path the agent plays $a=0$).
--
--   **Formalization Note.** Strict monotonicity in $\theta$ is for $a>0$ ($\tilde v(\cdot,\lambda,0)\equiv0$). "Linear" is affine (the paper's example $(\theta+\lambda)a-a^2/2$). $a^*$ is any selection of optimal actions that is weakly increasing in $\mu$ and $F$-integrable in $\lambda$; integrability makes the expected action a real number.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section 6.1, pp. 22-23 (PDF 23-24)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes

open MeasureTheory Set

namespace UnanimousConsent

/-- The model with a richer action space (Section 6.1, pp. 22-23). The prior `G`, type space
`Λ`, type distribution `F` and the principal's state payoff `u` are as in the baseline model.
After a proposal the agent chooses an action `a ∈ A`; the principal gets `u(θ) · a` and a
type-`λ` agent gets `ṽ(θ, λ, a)` (`vt θ l a`). `astar µ λ` is the type-`λ` agent's optimal
action `a*(µ, λ)` at posterior mean `µ`. -/
structure RichEnv where
  G : Measure ℝ
  Λ : Set ℝ
  F : Measure ℝ
  u : ℝ → ℝ
  /-- the action space `A ⊆ [0, ∞)` -/
  A : Set ℝ
  /-- the agent's payoff `ṽ(θ, λ, a)` -/
  vt : ℝ → ℝ → ℝ → ℝ
  /-- the selected optimal action `a*(µ, λ)` -/
  astar : ℝ → ℝ → ℝ

/-- The assumptions of Section 6.1 (pp. 22-23), on top of the baseline assumptions on `G`, `F`,
`Λ` and `u` (Section 2):

* `A ⊆ [0, ∞)` and `0 ∈ A` (rejection);
* `ṽ(θ, λ, 0) = 0`;
* `ṽ` is linear (affine) in `θ`, and strictly increasing in `θ` for every action `a > 0`;
* `ṽ` is supermodular in `(θ, a)` (increasing differences);
* `a*(µ, λ)` is an optimal action of a type-`λ` agent with posterior mean `µ ∈ Θ`
  (by linearity, `E_ψ ṽ(θ, λ, a) = ṽ(µ, λ, a)`), weakly increasing in `µ`, and `F`-integrable
  in `λ`.

**Formalization Note.** `ṽ(θ, λ, 0) = 0` is constant in `θ`, so strict monotonicity is required
for `a > 0` only. The paper presupposes an optimal action and derives its monotonicity from
supermodularity; here `a*` is any monotone selection of optimal actions. Integrability of
`a*(µ, ·)` makes the expected action a real number (it excludes only non-integrable optimal
actions when `A` is unbounded). -/
structure RichEnv.Standing (R : RichEnv) : Prop where
  G_prob : IsProbabilityMeasure R.G
  G_supp : R.G stateSpaceᶜ = 0
  G_density : R.G ≪ volume
  Λ_meas : MeasurableSet R.Λ
  F_prob : IsProbabilityMeasure R.F
  F_supp : R.F R.Λᶜ = 0
  u_meas : Measurable R.u
  u_bdd : ∃ C : ℝ, ∀ θ ∈ stateSpace, |R.u θ| ≤ C
  u_neg : ∃ θ ∈ stateSpace, R.u θ < 0
  u_pos : ∃ θ ∈ stateSpace, 0 < R.u θ
  A_nonneg : R.A ⊆ Ici 0
  zero_mem_A : (0 : ℝ) ∈ R.A
  vt_zero : ∀ θ l, R.vt θ l 0 = 0
  vt_affine : ∀ l a, ∃ c d : ℝ, ∀ θ, R.vt θ l a = c * θ + d
  vt_strictMono : ∀ l ∈ R.Λ, ∀ a ∈ R.A, 0 < a → StrictMono (fun θ => R.vt θ l a)
  vt_supermodular : ∀ l ∈ R.Λ, ∀ θ θ' : ℝ, θ ≤ θ' → ∀ a ∈ R.A, ∀ a' ∈ R.A, a ≤ a' →
    R.vt θ l a' - R.vt θ l a ≤ R.vt θ' l a' - R.vt θ' l a
  astar_mem : ∀ μ ∈ stateSpace, ∀ l ∈ R.Λ, R.astar μ l ∈ R.A
  astar_opt : ∀ μ ∈ stateSpace, ∀ l ∈ R.Λ, ∀ a ∈ R.A, R.vt μ l a ≤ R.vt μ l (R.astar μ l)
  astar_mono : ∀ l ∈ R.Λ, MonotoneOn (fun μ => R.astar μ l) stateSpace
  astar_integrable : ∀ μ ∈ stateSpace, Integrable (R.astar μ) R.F

/-- The posterior mean `∫ θ dψ(θ)`. -/
noncomputable def postMean (ψ : Posterior) : ℝ := ∫ θ, θ ∂(ψ : Measure ℝ)

/-- The expected action `E_λ[a*(µ, λ)]` after a proposal accompanied by the posterior `ψ` with
mean `µ`; it replaces the acceptance probability of the baseline model. -/
noncomputable def RichEnv.expAction (R : RichEnv) (ψ : Posterior) : ℝ :=
  ∫ l, R.astar (postMean ψ) l ∂(R.F)

/-- Trustworthiness of an outcome `(τ, P)` with the richer action space (Definition 1, with the
principal's payoff `m_u(ψ) · E_λ[a*(µ(ψ̃), λ)]` after reporting `ψ̃`; off path the agent plays
`a = 0`). -/
def RichEnv.IsTrustworthy (R : RichEnv) (τ : Measure Posterior) (P : Set Posterior) : Prop :=
  IsTrustworthyWith (meanPayoff R.u) R.expAction τ P

/-- The principal's value `∫ 1_P(ψ) · m_u(ψ) · E_λ[a*(µ(ψ), λ)] dτ(ψ)` with the richer action
space. -/
noncomputable def RichEnv.value (R : RichEnv) (τ : Measure Posterior) (P : Set Posterior) : ℝ :=
  valueWith (meanPayoff R.u) R.expAction τ P

end UnanimousConsent


