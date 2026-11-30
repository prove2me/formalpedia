-- Prove2me | solution 1 for FoundationsML.ModelSelection.excess_error_eq_bayes_score_indicator_diff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:03:25.497138+00:00
-- url     : https://prove2.me/submissions/8a53c0d3-1c9b-4d79-8647-e8eaa2df6c1e

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_ac.hex_1c.Thm_FoundationsML_ModelSelection_scoring_risk_eq_bayes_score_form

open MeasureTheory

namespace FoundationsML.ModelSelection.L45DAux

lemma integ {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (g : X → ℝ) (hg : Measurable g) :
    Integrable (fun x => 2 * FoundationsML.ModelSelection.BayesScore η x *
      (if g x < 0 then (1 : ℝ) else 0) + (1 - η x)) DX := by
  have hb : Measurable (FoundationsML.ModelSelection.BayesScore η) := by
    unfold FoundationsML.ModelSelection.BayesScore; exact hη_meas.sub measurable_const
  have m1 : Measurable (fun x => if g x < 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt hg measurable_const) measurable_const measurable_const
  refine Integrable.of_bound
    (((measurable_const.mul hb).mul m1).add (measurable_const.sub hη_meas)).aestronglyMeasurable
    3 (Filter.Eventually.of_forall fun x => ?_)
  obtain ⟨h0, h1⟩ := hη x
  simp only [FoundationsML.ModelSelection.BayesScore, Real.norm_eq_abs]
  rw [abs_le]
  split_ifs <;> constructor <;> nlinarith

end FoundationsML.ModelSelection.L45DAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.L45DAux in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) =
      ∫ x, 2 * BayesScore η x *
        ((if h x < 0 then (1 : ℝ) else 0) - (if BayesScore η x < 0 then (1 : ℝ) else 0)) ∂DX := by
  have hb : Measurable (BayesScore η) := by
    unfold BayesScore; exact hη_meas.sub measurable_const
  rw [scoring_risk_eq_bayes_score_form DX η h,
    scoring_risk_eq_bayes_score_form DX η (BayesScore η),
    ← integral_sub (integ DX η hη_meas hη h hh_meas) (integ DX η hη_meas hη _ hb)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring
