-- Prove2me | Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
-- name    : UnanimousConsent_PStar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:07.719491+00:00
-- url     : https://prove2.me/theorems/7527715e-5ae7-5634-b7f0-3c305e5a1628
-- title:
--   Problem (P*): objective J, feasibility (IC-P'), solutions, the optimal value U(E) and the full-learning set
-- statement:
--   **Problem (P\*)** (Theorem 2, p. 12). For measurable $\Theta_1\subseteq\Theta$,
--   $$J(\Theta_1)=\int_{\Theta_1}u\,dG\cdot F\{\lambda\in\Lambda:\textstyle\int_{\Theta_1}v(\theta,\lambda)\,dG(\theta)\ge0\}$$
--   (footnote 20: the randomness is in $\lambda$). $\Theta_1$ is **feasible** if it is a measurable subset of $\Theta$ and (IC-P') $\int_{\Theta\setminus\Theta_1}u\,dG\le0$ holds when $\Theta_1\ne\emptyset$. $\Theta_1$ **solves** (P\*) if it is feasible and $J(\Theta_1)\ge J(\Theta_1')$ for every feasible $\Theta_1'$. $U(E)$ (p. 13) is the supremum of $J$ over feasible sets. The full-learning proposal states are $\Theta^p_1=\{\theta\in\Theta:u(\theta)\ge0\}$ (p. 13).
--
--   **Formalization Note.** $U(E)$ is a real supremum over a nonempty ($\emptyset$ is feasible) set, bounded above by $\sup_\Theta|u|$ under the standing assumptions. The acceptance condition is unnormalized, as printed.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Theorem 2 and Problem (P*), p. 12 (PDF 13); Section 3, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model

open MeasureTheory Set

namespace UnanimousConsent

/-- The objective of Problem (P*) (Theorem 2, p. 12):
`J(Θ₁) = ∫_{Θ₁} u dG · Pr[∫_{Θ₁} v(θ, λ) dG(θ) ≥ 0]`, the probability being the `F`-measure of
the accepting types in `Λ` (footnote 20: the randomness comes from `λ`).

**Formalization Note.** The acceptance condition is written unnormalized, `∫_{Θ₁} v dG ≥ 0`,
exactly as printed; no conditional mean is formed. -/
noncomputable def Env.J (E : Env) (Θ₁ : Set ℝ) : ℝ :=
  (∫ θ in Θ₁, E.u θ ∂E.G) * E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G}

/-- Feasibility in Problem (P*): `Θ₁ ⊆ Θ` is measurable (a test's signal rule `σ` is measurable,
so its proposal states are, p. 29) and satisfies (IC-P'): `∫_{Θ \ Θ₁} u dG ≤ 0` if `Θ₁ ≠ ∅`
(`Θ/Θ₁` in the paper is the set difference). -/
def Env.PStarFeasible (E : Env) (Θ₁ : Set ℝ) : Prop :=
  MeasurableSet Θ₁ ∧ Θ₁ ⊆ stateSpace ∧ (Θ₁ ≠ ∅ → ∫ θ in stateSpace \ Θ₁, E.u θ ∂E.G ≤ 0)

/-- `Θ₁` solves Problem (P*): it is feasible and `J(Θ₁) ≥ J(Θ₁')` for every feasible `Θ₁'`. -/
def Env.SolvesPStar (E : Env) (Θ₁ : Set ℝ) : Prop :=
  E.PStarFeasible Θ₁ ∧ ∀ Θ₁', E.PStarFeasible Θ₁' → E.J Θ₁' ≤ E.J Θ₁

/-- `U(E)`, the principal's optimal value in the environment `E` (Section 3, p. 13): the supremum
of `J` over the (P*)-feasible sets.

**Formalization Note.** A real supremum. The set is nonempty (`∅` is feasible) and, under the
standing assumptions, bounded above by `sup_Θ |u|`; Theorem 2 says it is attained. -/
noncomputable def Env.optValue (E : Env) : ℝ :=
  sSup (E.J '' {Θ₁ | E.PStarFeasible Θ₁})

/-- The proposal states under full learning (p. 13): `Θ^p_1 = {θ ∈ Θ | u(θ) ≥ 0}`. -/
def Env.fullLearningSet (E : Env) : Set ℝ := {θ | θ ∈ stateSpace ∧ 0 ≤ E.u θ}

end UnanimousConsent


