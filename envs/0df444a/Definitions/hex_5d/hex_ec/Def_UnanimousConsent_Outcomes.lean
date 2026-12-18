-- Prove2me | Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes
-- name    : UnanimousConsent_Outcomes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:38.158677+00:00
-- url     : https://prove2.me/theorems/5decca02-e64f-52ea-9834-8af027b89448
-- title:
--   Outcomes (τ, P), trustworthiness (Definition 1) and the principal's value in Problem (P)
-- statement:
--   **Outcomes and trustworthiness** (Section 3 and Definition 1, pp. 9-10). For a posterior $\psi$: $m_u(\psi)=\int u\,d\psi$, a type-$\lambda$ agent's expected payoff $\int v(\theta,\lambda)\,d\psi$, and the acceptance probability $q(\psi)=F\{\lambda\in\Lambda:\int v(\theta,\lambda)\,d\psi(\theta)\ge0\}$ (the agent accepts when indifferent).
--
--   An **outcome** is a test $\tau$ with a Borel **proposal set** $P$ of posteriors, after which the principal proposes on path. Her on-path payoff after $\psi$ is $\Pi(\psi)=1_P(\psi)\,m(\psi)\,q(\psi)$; reporting $\tilde\psi$ instead of the true $\psi$ yields at best $\max(0,\,m(\psi)\,1_P(\tilde\psi)\,q(\tilde\psi))$ (a report not accompanied by a proposal on path is rejected, footnote 15). $(\tau,P)$ is **trustworthy** if $\Pi(\psi)\ge\max(0,m(\psi)1_P(\tilde\psi)q(\tilde\psi))$ for all realizable $\psi,\tilde\psi$ ((IC-P)). Its **value** is $V(\tau,P)=\int\Pi\,d\tau$ (the objective of Problem (P)). A feasible outcome of Problem (P) is a trustworthy test with a Borel proposal set; an optimal outcome is feasible with maximal value.
--
--   The generic versions take the payoff $m$ and acceptance $q$ as parameters; they are reused for screening (known type) and for the richer action space.
--
--   **Formalization Note.** With $P=\{m_u\ge0\}$ this is exactly the paper's $U_t(\tilde s,s)$ and Definition 1. Choosing $P$ at $m_u=0$ encodes the principal-preferred equilibrium selection (p. 9). Trustworthiness with $\tilde\psi=\psi$ forces $\Pi\ge0$, so the principal proposes on path only where $m_u\ge0$ or the proposal is never accepted.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section 3 and Definition 1, pp. 9-10 (PDF 10-11)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests

open MeasureTheory Set

namespace UnanimousConsent

/-- The principal's expected payoff from a launched project at the posterior `ψ`,
`m_u(ψ) = E_{θ∼ψ}[u(θ)]`. -/
noncomputable def meanPayoff (u : ℝ → ℝ) (ψ : Posterior) : ℝ := ∫ θ, u θ ∂(ψ : Measure ℝ)

/-- A type-`λ` agent's expected payoff from accepting at the posterior `ψ`,
`E_{θ∼ψ}[v(θ, λ)]`. -/
noncomputable def agentGain (v : ℝ → ℝ → ℝ) (l : ℝ) (ψ : Posterior) : ℝ :=
  ∫ θ, v θ l ∂(ψ : Measure ℝ)

/-- The acceptance probability `q(ψ) = Pr[E_{θ∼ψ} v(θ, λ) ≥ 0]` of a proposal accompanied by
the (on-path) posterior `ψ`: the `F`-measure of the types in `Λ` that accept, an agent accepting
when indifferent (Section 3, p. 9). -/
noncomputable def acceptProb (E : Env) (ψ : Posterior) : ℝ :=
  E.F.real {l | l ∈ E.Λ ∧ 0 ≤ agentGain E.v l ψ}

/-- On-path payoff of the principal after the realized (and truthfully reported) posterior `ψ`,
for an outcome with proposal set `P` (the posteriors after which she proposes on path), payoff
from launching `m` and acceptance probability `q`: `Π(ψ) = 1_P(ψ) · m(ψ) · q(ψ)`. -/
noncomputable def onPath (m q : Posterior → ℝ) (P : Set Posterior) (ψ : Posterior) : ℝ :=
  P.indicator (fun ψ => m ψ * q ψ) ψ

/-- The principal's best payoff when the realized posterior is `ψ` and she reports `ψ̃` instead:
she proposes or forgoes optimally, and the agent accepts a report only if a proposal accompanies
it on path (footnote 15, p. 9), so the payoff is `max(0, m(ψ) · 1_P(ψ̃) · q(ψ̃))`. -/
noncomputable def deviation (m q : Posterior → ℝ) (P : Set Posterior) (ψt ψ : Posterior) : ℝ :=
  max 0 (m ψ * P.indicator q ψt)

/-- Trustworthiness (Definition 1, p. 10, and (IC-P)): for any two realizable signals `ψ, ψ̃`
of the test, truthful reporting of `ψ` (with the on-path proposal decision) is weakly better than
reporting `ψ̃`: `Π(ψ) ≥ max(0, m(ψ) · 1_P(ψ̃) · q(ψ̃))`. Taking `ψ̃ = ψ` forces `Π(ψ) ≥ 0`, so the
principal proposes on path only where `m ≥ 0` (or the proposal is never accepted).

**Formalization Note.** The outcome carries the proposal set `P`. With `P = {m ≥ 0}` the
condition is exactly Definition 1 for the paper's `U_t(s̃, s)`; a free choice of `P` at `m = 0`
encodes the principal-preferred equilibrium selection (p. 9). -/
def IsTrustworthyWith (m q : Posterior → ℝ) (τ : Measure Posterior) (P : Set Posterior) : Prop :=
  ∀ ψ ∈ realizable τ, ∀ ψt ∈ realizable τ, deviation m q P ψt ψ ≤ onPath m q P ψ

/-- The principal's expected payoff `E_s[U_t(s, s)] = ∫ Π dτ` from an outcome. -/
noncomputable def valueWith (m q : Posterior → ℝ) (τ : Measure Posterior) (P : Set Posterior) :
    ℝ :=
  ∫ ψ, onPath m q P ψ ∂τ

/-- Trustworthiness of an outcome `(τ, P)` in the baseline model (Definition 1). -/
def Env.IsTrustworthy (E : Env) (τ : Measure Posterior) (P : Set Posterior) : Prop :=
  IsTrustworthyWith (meanPayoff E.u) (acceptProb E) τ P

/-- The principal's value `V(τ, P) = ∫ 1_P(ψ) · m_u(ψ) · q(ψ) dτ(ψ)` of an outcome in the
baseline model (objective of Problem (P), p. 10). -/
noncomputable def Env.value (E : Env) (τ : Measure Posterior) (P : Set Posterior) : ℝ :=
  valueWith (meanPayoff E.u) (acceptProb E) τ P

/-- A feasible outcome of Problem (P) (p. 10): a test `τ` with a Borel proposal set `P` that is
trustworthy. -/
def Env.IsFeasibleOutcome (E : Env) (τ : Measure Posterior) (P : Set Posterior) : Prop :=
  IsTest E.G τ ∧ MeasurableSet P ∧ E.IsTrustworthy τ P

/-- An optimal outcome of Problem (P): feasible, and its value is at least the value of every
feasible outcome. -/
def Env.IsOptimalOutcome (E : Env) (τ : Measure Posterior) (P : Set Posterior) : Prop :=
  E.IsFeasibleOutcome τ P ∧
    ∀ τ' P', E.IsFeasibleOutcome τ' P' → E.value τ' P' ≤ E.value τ P

end UnanimousConsent


