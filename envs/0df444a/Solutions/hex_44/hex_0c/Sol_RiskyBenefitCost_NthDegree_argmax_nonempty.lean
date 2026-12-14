-- Prove2me | solution 1 for RiskyBenefitCost.NthDegree.argmax_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:15.657701+00:00
-- url     : https://prove2.me/submissions/6eb69860-a4f2-427d-b948-8aea312ad076

import Mathlib
import Definitions.hex_1d.hex_0a.Def_RiskyBenefitCost_NthDegree_Model

open MeasureTheory ProbabilityTheory RiskyBenefitCost.NthDegree

theorem solution (xl xu x0 z0 : ℝ) (hxl : 0 ≤ xl) (hlt : xl < xu)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Icc xl xu)ᶜ = 0)
    (B : Set ℝ) (hB : IsCompact B) (hBne : B.Nonempty) (f : ℝ → ℝ) (hf : ContinuousOn f B)
    (U : ℝ → ℝ) (hU : Continuous U) (hUmono : Monotone U) :
    (argmaxSet B (EU U f x0 z0 μ)).Nonempty := by
  let F := fun b x : ℝ => U (f b * (x - x0) + z0)
  have hf₁ : ContinuousOn (fun p : ℝ × ℝ => f p.1) (B ×ˢ Set.Icc xl xu) :=
    hf.comp' continuous_fst.continuousOn (fun _ hp => hp.1)
  have hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (B ×ˢ Set.Icc xl xu) :=
    hU.comp_continuousOn'
      ((hf₁.mul (continuous_snd.continuousOn.sub continuousOn_const)).add continuousOn_const)
  obtain ⟨C, hC⟩ := (hB.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hsupport : ∀ᵐ x ∂μ, x ∈ Set.Icc xl xu := ae_iff.mpr hμ
  have hEU : ContinuousOn (EU U f x0 z0 μ) B := by
    refine continuousOn_of_dominated (μ := μ) (F := F) ?_ ?_ (integrable_const C) ?_
    · intro b _
      have h : Continuous (F b) :=
        hU.comp ((continuous_const.mul (continuous_id.sub continuous_const)).add continuous_const)
      exact h.aestronglyMeasurable
    · intro b hb
      filter_upwards [hsupport] with x hx using hC (b, x) ⟨hb, hx⟩
    · exact Filter.Eventually.of_forall fun x =>
        hU.comp_continuousOn' ((hf.mul continuousOn_const).add continuousOn_const)
  obtain ⟨b, hb, hmax⟩ := hB.exists_isMaxOn hBne hEU
  exact ⟨b, hb, fun _ hb' => hmax hb'⟩
