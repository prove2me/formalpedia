-- Prove2me | Definitions.hex_75.hex_c9.Def_UnanimousConsent_Screening
-- name    : UnanimousConsent_Screening
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:54.94733+00:00
-- url     : https://prove2.me/theorems/75c96ddb-0bd0-553f-a332-7dbd5e492e33
-- title:
--   The pair (p, µ) of a deterministic binary test; screening mechanisms, (IC-A), admissibility and optimality (Sections 5, A.6, A.7)
-- statement:
--   **The pair $(p,\mu)$** (Section A.6, p. 31). A measurable $\Theta_1\subseteq\Theta$ induces $(p,\mu)$ if $G(\Theta_1)=p$ and $\int_{\Theta_1}\theta\,dG=p\mu$ (the expected state upon proposal, unnormalized).
--
--   **Screening mechanisms** (Section 5, p. 18; Section A.7, pp. 34-35). By the revelation principle, a menu is a mechanism assigning to each reported type $\lambda$ an outcome $(\tau_\lambda,P_\lambda)$: a test and the posteriors after which the principal proposes. A type-$\lambda$ agent reporting $\lambda'$ gets $W(\lambda,\lambda')=\int1_{P_{\lambda'}}(\psi)\max(\int v(\theta,\lambda)\,d\psi,0)\,d\tau_{\lambda'}(\psi)$ (accept iff the expected payoff is $\ge0$). The principal's payoff from a truthful type $\lambda$ is $\int1_{P_\lambda}(\psi)\,m_u(\psi)\,1\{\int v(\theta,\lambda)d\psi\ge0\}\,d\tau_\lambda(\psi)$.
--
--   A mechanism is **admissible** if for every $\lambda\in\Lambda$, $\tau_\lambda$ is a test, $P_\lambda$ is Borel and $(\tau_\lambda,P_\lambda)$ is trustworthy for the principal who knows $\lambda$ (Definition 1 with $q$ replaced by the type's acceptance, i.e. (IC-P'')); (IC-A) $W(\lambda,\lambda)\ge W(\lambda,\lambda')$ for all $\lambda,\lambda'\in\Lambda$; and the principal's payoff is a.e. measurable in $\lambda$. Its value is $E_\lambda$ of the principal's payoff; it is **optimal** if admissible with maximal value. The constant mechanism offers one outcome to all types (a singleton menu).
--
--   **Formalization Note.** The a.e. measurability makes $E_\lambda[\cdot]$ defined; the paper leaves it implicit. Problem (S) of p. 35 is the paper's $(p,\mu)$ reduction of this problem over deterministic binary tests (a proof device), not the definition.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section 5, p. 18 (PDF 19); Sections A.6-A.7, pp. 31-35 (PDF 32-36)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes

open MeasureTheory Set

namespace UnanimousConsent

/-- The pair `(p, µ)` of a deterministic binary test (Section A.6, p. 31): the measurable set
`Θ₁ ⊆ Θ` of proposal states induces `(p, µ)` if the proposal signal has probability
`p = G(Θ₁)` and the expected state upon proposal is `µ`, written unnormalized as
`∫_{Θ₁} θ dG = p · µ`. -/
def InducesPair (G : Measure ℝ) (Θ₁ : Set ℝ) (p μ : ℝ) : Prop :=
  MeasurableSet Θ₁ ∧ Θ₁ ⊆ stateSpace ∧ G.real Θ₁ = p ∧ ∫ θ in Θ₁, θ ∂G = p * μ

/-- A screening mechanism (Section 5, p. 18; Section A.7, p. 34), in the revelation-principle
form the paper uses: to every reported type `λ` it assigns an outcome, a test `τ λ` (posterior
formulation) with the proposal set `P λ` the principal uses on path after that report. The menu
offered is the set of these outcomes. -/
structure Mechanism where
  /-- the test assigned to the report `λ` -/
  τ : ℝ → Measure Posterior
  /-- the posteriors after which the principal proposes, given the report `λ` -/
  P : ℝ → Set Posterior

/-- Acceptance of a type known to be `λ`: `1` if `E_ψ v(θ, λ) ≥ 0` (ties accepted), else `0`. -/
noncomputable def knownTypeAccept (E : Env) (l : ℝ) (ψ : Posterior) : ℝ :=
  if 0 ≤ agentGain E.v l ψ then 1 else 0

/-- The expected payoff `W(λ, λ')` of a type-`λ` agent who reports `λ'`: he faces the test
`τ λ'`, is proposed to after the posteriors in `P λ'` (a non-proposal is never accepted), and
accepts a proposal iff his expected payoff is `≥ 0`. -/
noncomputable def Mechanism.agentPayoff (E : Env) (M : Mechanism) (l l' : ℝ) : ℝ :=
  ∫ ψ, (M.P l').indicator (fun ψ => max (agentGain E.v l ψ) 0) ψ ∂(M.τ l')

/-- The principal's expected payoff when the agent truthfully reports `λ`:
`∫ 1_{P λ}(ψ) · m_u(ψ) · 1{E_ψ v(θ, λ) ≥ 0} dτ_λ(ψ)`. -/
noncomputable def Mechanism.principalPayoff (E : Env) (M : Mechanism) (l : ℝ) : ℝ :=
  valueWith (meanPayoff E.u) (knownTypeAccept E l) (M.τ l) (M.P l)

/-- An admissible screening mechanism (Section A.7, pp. 34-35):

* for every report `λ ∈ Λ`, `τ λ` is a test, `P λ` is Borel, and the outcome is trustworthy
  for the principal who knows the reported type (Definition 1 with the acceptance probability
  replaced by `1{E_ψ v(θ, λ) ≥ 0}`; (IC-P'') of Problem (S));
* (IC-A): truthful reporting is optimal for every type, `W(λ, λ) ≥ W(λ, λ')` for all
  `λ, λ' ∈ Λ`;
* the principal's payoff is (a.e.) measurable in the type, so that its expectation is defined.

**Formalization Note.** The last clause is an encoding: the paper takes `E_λ` of the payoff
without comment. -/
def Mechanism.IsAdmissible (E : Env) (M : Mechanism) : Prop :=
  (∀ l ∈ E.Λ, IsTest E.G (M.τ l) ∧ MeasurableSet (M.P l) ∧
      IsTrustworthyWith (meanPayoff E.u) (knownTypeAccept E l) (M.τ l) (M.P l)) ∧
    (∀ l ∈ E.Λ, ∀ l' ∈ E.Λ, M.agentPayoff E l l' ≤ M.agentPayoff E l l) ∧
    AEStronglyMeasurable (M.principalPayoff E) E.F

/-- The principal's expected payoff `E_λ[…]` from a screening mechanism. -/
noncomputable def Mechanism.value (E : Env) (M : Mechanism) : ℝ :=
  ∫ l, M.principalPayoff E l ∂E.F

/-- An optimal screening mechanism: admissible, with value at least that of every admissible
mechanism. -/
def Mechanism.IsOptimal (E : Env) (M : Mechanism) : Prop :=
  M.IsAdmissible E ∧ ∀ M' : Mechanism, M'.IsAdmissible E → M'.value E ≤ M.value E

/-- The mechanism that offers the single outcome `(τ, P)` to every type (a singleton menu). -/
def constMechanism (τ : Measure Posterior) (P : Set Posterior) : Mechanism :=
  ⟨fun _ => τ, fun _ => P⟩

end UnanimousConsent


