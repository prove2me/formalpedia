-- Prove2me | solution 1 for FoundationsML.ModelSelection.excess_error_le_mismatch_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:28:06.185686+00:00
-- url     : https://prove2.me/submissions/a3e01c37-344d-4e78-9a46-e170e5ca3d05

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_7e.hex_d8.Thm_FoundationsML_ModelSelection_excess_error_identity

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      2 * ∫ x, |BayesScore η x| * (if h x * BayesScore η x ≤ 0 then (1 : ℝ) else 0) ∂DX := by
  have hb : Measurable (BayesScore η) := by
    unfold BayesScore; exact hη_meas.sub measurable_const
  rw [excess_error_identity DX η hη_meas hη h hh_meas]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => ?_)) ?_
    (Filter.Eventually.of_forall (fun x => ?_))
  · exact mul_nonneg (abs_nonneg _) (by split_ifs <;> norm_num)
  · have hm : Measurable (fun x => if h x * BayesScore η x ≤ 0 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le (hh_meas.mul hb) measurable_const)
        measurable_const measurable_const
    refine Integrable.of_bound (hb.abs.mul hm).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => ?_))
    obtain ⟨h0, h1⟩ := hη x
    have : |BayesScore η x| ≤ 1 := by
      unfold BayesScore; rw [abs_le]; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_mul]
    split_ifs <;> simp <;> linarith
  · simp only
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split_ifs with A B B <;> try norm_num
    exfalso; apply B
    rcases A with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact mul_nonpos_of_nonpos_of_nonneg a1.le a2
    · exact mul_nonpos_of_nonneg_of_nonpos a1 a2.le
