-- Prove2me | Definitions.hex_a3.hex_75.Def_UnanimousConsent_MultiAgent
-- name    : UnanimousConsent_MultiAgent
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:11.274321+00:00
-- url     : https://prove2.me/theorems/a375274f-cbc9-59d5-93c2-04f5739319b5
-- title:
--   Multiple agents under unanimity: the all-accept event, the multi-agent objective and the pivotal type law F_pivotal (Section 6.2)
-- statement:
--   **Multiple agents** (Section 6.2, pp. 23-24). Agents $i\in I=\{1,\dots,n\}$ with types $\lambda_i$, payoff $v(\theta,\lambda_i)$; the project is launched iff the principal proposes and every agent accepts. For a joint law $Q$ of $(\lambda_1,\dots,\lambda_n)$: the event that all accept proposal states $\Theta_1$ is $\{\lambda:\forall i,\ \lambda_i\in\Lambda,\ \int_{\Theta_1}v(\theta,\lambda_i)\,dG\ge0\}$; the multi-agent objective is $\int_{\Theta_1}u\,dG\cdot Q(\text{all accept})$; the pivotal type law $F_{\text{pivotal}}$ is the law of $\min_i\lambda_i$ under $Q$.
--
--   **Formalization Note.** The paper gives agent $i$ the distribution $F_i$ without specifying the joint law; any joint law $Q$ (with marginals $F_i$) is allowed, independence being a special case.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section 6.2, pp. 23-24 (PDF 24-25)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model

open MeasureTheory Set

namespace UnanimousConsent

/-- The event, in the profile `(λ_1, …, λ_n)` of the `n` agents' types, that every agent has a
type in `Λ` and accepts a proposal with proposal states `Θ₁`:
`∫_{Θ₁} v(θ, λ_i) dG(θ) ≥ 0` for all `i ∈ I` (Section 6.2, pp. 23-24). -/
def allAccept (E : Env) {n : ℕ} (Θ₁ : Set ℝ) : Set (Fin n → ℝ) :=
  {l | ∀ i, l i ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ (l i) ∂E.G}

/-- The objective of the multi-agent problem (Section 6.2, p. 24):
`∫_{Θ₁} u dG · Pr[∫_{Θ₁} v(θ, λ_i) dG(θ) ≥ 0, ∀ i ∈ I]`, for a joint law `Q` of the types. -/
noncomputable def multiObj (E : Env) {n : ℕ} (Q : Measure (Fin n → ℝ)) (Θ₁ : Set ℝ) : ℝ :=
  (∫ θ in Θ₁, E.u θ ∂E.G) * Q.real (allAccept E Θ₁)

/-- The law `F_pivotal` of the pivotal agent's type `λ_pivotal = min_{i ∈ I} λ_i` under the joint
law `Q` of the types (Section 6.2, p. 24). -/
noncomputable def pivotalLaw {n : ℕ} (Q : Measure (Fin n → ℝ)) : Measure ℝ :=
  Q.map (fun l => ⨅ i, l i)

end UnanimousConsent


