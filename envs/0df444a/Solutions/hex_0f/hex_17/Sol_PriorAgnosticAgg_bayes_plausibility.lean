-- Prove2me | solution 1 for PriorAgnosticAgg.bayes_plausibility
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:52:58.012452+00:00
-- url     : https://prove2.me/submissions/ab868b9a-d338-49f2-bcfa-2d68c59e7ca4

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg


universe u
namespace PriorAgnosticAgg
open MeasureTheory Set

namespace Instance
variable (I : Instance.{u})

lemma theta_mem (p : Bool × I.S₁ × I.S₂) : I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  unfold theta stateVal; split_ifs <;> constructor <;> linarith

lemma measurable_theta : Measurable I.theta := by
  unfold theta stateVal
  exact (Measurable.of_discrete (f := fun b : Bool => if b then I.θ₂ else I.θ₁)).comp measurable_fst

lemma integrable_theta : Integrable I.theta I.law :=
  Integrable.of_bound I.measurable_theta.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      have := I.theta_mem p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

lemma sigma₁_le : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_fst.comp measurable_snd).comap_le
lemma sigma₂_le : I.sigma₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_snd.comp measurable_snd).comap_le
lemma sigma₁₂_le : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  measurable_snd.comap_le
end Instance

/-- Bayes plausibility (arXiv:2604.24517v2, Section 1.1 p. 4 and Section 5 p. 19): the mean of each
expert's marginal forecast distribution equals the prior mean `μ = E_{θ∼λ}[θ]`; hence a marginal-aware
aggregator can infer `μ` from either marginal. -/
theorem bayes_plausibility (I : Instance.{u}) :
    ∫ x, x ∂I.reportLaw₁ = ∫ p, I.theta p ∂I.law ∧ ∫ x, x ∂I.reportLaw₂ = ∫ p, I.theta p ∂I.law := by
  have h1 : Measurable I.report₁ := (stronglyMeasurable_condExp.mono I.sigma₁_le).measurable
  have h2 : Measurable I.report₂ := (stronglyMeasurable_condExp.mono I.sigma₂_le).measurable
  constructor
  · unfold Instance.reportLaw₁
    rw [integral_map h1.aemeasurable (by fun_prop)]
    exact integral_condExp I.sigma₁_le
  · unfold Instance.reportLaw₂
    rw [integral_map h2.aemeasurable (by fun_prop)]
    exact integral_condExp I.sigma₂_le

end PriorAgnosticAgg

open PriorAgnosticAgg MeasureTheory in
theorem solution (I : Instance.{u}) :
    ∫ x, x ∂I.reportLaw₁ = ∫ p, I.theta p ∂I.law ∧ ∫ x, x ∂I.reportLaw₂ = ∫ p, I.theta p ∂I.law :=
  bayes_plausibility I
