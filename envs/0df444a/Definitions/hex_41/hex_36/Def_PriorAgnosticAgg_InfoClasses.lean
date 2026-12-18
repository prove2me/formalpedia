-- Prove2me | Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
-- name    : PriorAgnosticAgg_InfoClasses
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:37.717181+00:00
-- url     : https://prove2.me/theorems/4136cceb-942d-5550-a900-82b33a4ded93
-- title:
--   Sections 3-4 — conditionally independent, Blackwell-ordered and general information structures (Π_CI, Π_BO, Π)
-- statement:
--   Three classes of instances. **Conditionally independent** ($\Pi_{CI}$, p. 8): for each state $\theta$ the two signals are independent given $\theta$, $\pi(s_1, s_2 \mid \theta) = \pi_1(s_1 \mid \theta)\,\pi_2(s_2 \mid \theta)$, written without division as $\pi(\theta, A_1 \times A_2)\,\pi(\theta) = \pi(\theta, A_1 \times S_2)\,\pi(\theta, S_1 \times A_2)$ for all measurable $A_1, A_2$. **Blackwell-ordered** ($\Pi_{BO}$, p. 17): one expert, either one, observes a signal $s_j$ that is sufficient for $(s_1, s_2)$ with respect to the state, i.e. $\Pr[\theta = \theta_2 \mid s_1, s_2] = \Pr[\theta = \theta_2 \mid s_j]$ almost surely. **General** ($\Pi$, p. 18): all instances. Also: an instance has *at most two signals per expert* if each expert's signal is carried, with probability one, by a set of at most two points (Lemma 3.3).
--
--   $\mathrm{Reg}_{\Pi_{CI}}$, $\mathrm{Reg}_{\Pi_{BO}}$ and $\mathrm{Reg}_{\Pi}$ are the worst-case regrets over all state spaces and all instances of the class.
--
--   **Formalization Note** The Blackwell class is read symmetrically: the aggregator does not know which expert is better informed (the source's "without loss of generality expert 2" names the better-informed expert of a given structure).
-- source:
--   Zhi Chen, Cheng Peng and Wei Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, Section 3, p. 8; Section 4.1, p. 17; Section 4.2, p. 18; Lemma 3.3, p. 10

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u

namespace PriorAgnosticAgg

open MeasureTheory

namespace Instance

variable (I : Instance.{u})

/-- Conditional independence (arXiv:2604.24517v2, Section 3, p. 8): for every state `θ` the signals are
independent given `θ`, `π(s₁, s₂ | θ) = π₁(s₁ | θ) π₂(s₂ | θ)`.  Written without division, for all
measurable `A₁ ⊆ S₁`, `A₂ ⊆ S₂`:
`π(θ, A₁ × A₂) · π(θ) = π(θ, A₁ × S₂) · π(θ, S₁ × A₂)` (vacuous for a state of prior probability 0). -/
def IsCI : Prop :=
  ∀ (b : Bool) (A₁ : Set I.S₁) (A₂ : Set I.S₂), MeasurableSet A₁ → MeasurableSet A₂ →
    I.law ({b} ×ˢ A₁ ×ˢ A₂) * I.law ({b} ×ˢ Set.univ ×ˢ Set.univ)
      = I.law ({b} ×ˢ A₁ ×ˢ Set.univ) * I.law ({b} ×ˢ Set.univ ×ˢ A₂)

/-- The indicator of the high state `θ₂`. -/
def highInd : Bool × I.S₁ × I.S₂ → ℝ := fun p => if p.1 then 1 else 0

/-- Blackwell order (arXiv:2604.24517v2, Section 4.1, p. 17), read symmetrically: one of the experts,
either one, has a signal `s_j` that is sufficient for `(s₁, s₂)` with respect to the state, i.e. the
state is conditionally independent of the other signal given `s_j`:
`Pr[θ = θ₂ | s₁, s₂] = Pr[θ = θ₂ | s_j]` `π`-almost surely. -/
def IsBlackwellOrdered : Prop :=
  condExp I.sigma₁₂ I.law I.highInd =ᵐ[I.law] condExp I.sigma₂ I.law I.highInd ∨
    condExp I.sigma₁₂ I.law I.highInd =ᵐ[I.law] condExp I.sigma₁ I.law I.highInd

/-- Each expert's signal takes at most two values with positive probability:
`|supp(π_i)| ≤ 2` for `i ∈ [2]` (arXiv:2604.24517v2, Lemma 3.3, p. 10). -/
def TwoSignals : Prop :=
  ∃ (T₁ : Finset I.S₁) (T₂ : Finset I.S₂), T₁.card ≤ 2 ∧ T₂.card ≤ 2 ∧
    I.law {p | p.2.1 ∉ T₁} = 0 ∧ I.law {p | p.2.2 ∉ T₂} = 0

end Instance

/-- `Reg_{Π_CI}[f]`: worst-case regret over all state spaces and all conditionally independent
information structures (arXiv:2604.24517v2, pp. 7-8). -/
noncomputable def RegCI (f : ℝ → ℝ → ℝ) : EReal := Reg.{u} f Instance.IsCI

/-- `Reg_{Π_BO}[f]`: worst-case regret over all state spaces and all Blackwell-ordered information
structures (either expert may be the better informed; arXiv:2604.24517v2, p. 17). -/
noncomputable def RegBO (f : ℝ → ℝ → ℝ) : EReal := Reg.{u} f Instance.IsBlackwellOrdered

/-- `Reg_Π[f]`: worst-case regret over all state spaces and all information structures
(arXiv:2604.24517v2, Section 4.2, p. 18). -/
noncomputable def RegGen (f : ℝ → ℝ → ℝ) : EReal := Reg.{u} f (fun _ => True)

end PriorAgnosticAgg


