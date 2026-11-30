-- Prove2me | solution 1 for FoundationsML.ModelSelection.logistic_excess_risk_ge_probability_estimation_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:50.638134+00:00
-- url     : https://prove2.me/submissions/9a66d705-3c9c-49a3-a094-05d600502b9f

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_a7.hex_bf.Thm_BanditAlgorithm_bernoulli_relative_entropy_pinsker


open MeasureTheory FoundationsML.ModelSelection BanditAlgorithm

lemma lkl_mul_log_mul (a b : ℝ) (hb : 0 < b) :
    a * Real.log (a * b) = a * Real.log a + a * Real.log b := by
  rcases eq_or_ne a 0 with ha | ha
  · subst ha; simp
  · rw [Real.log_mul ha hb.ne']; ring

lemma lkl_negMulLog_le (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : |a * Real.log a| ≤ 1 := by
  rcases eq_or_lt_of_le h0 with ha | ha
  · subst ha; simp
  · have hl : Real.log a ≤ 0 := Real.log_nonpos h0 h1
    have hl2 : 1 - 1 / a ≤ Real.log a := by
      have := Real.one_sub_inv_le_log_of_pos ha; simpa [one_div] using this
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h0 hl)]
    have : a * (1 - 1 / a) ≤ a * Real.log a := mul_le_mul_of_nonneg_left hl2 h0
    have e : a * (1 - 1 / a) = a - 1 := by field_simp
    linarith

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    2 / Real.log 2 * ∫ x, (η x - 1 / (1 + Real.exp (-h x))) ^ 2 ∂DX ≤
      ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX := by
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpt : ∀ x, 2 / Real.log 2 * (η x - 1 / (1 + Real.exp (-h x))) ^ 2 ≤
      PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x) -
      (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) := by
    intro x
    obtain ⟨h0, h1⟩ := hη x
    set q := 1 / (1 + Real.exp (-h x)) with hq
    have p1 : 0 < 1 + Real.exp (-h x) := by positivity
    have p2 : 0 < 1 + Real.exp (h x) := by positivity
    have hq0 : 0 < q := by rw [hq]; positivity
    have h1q : 1 - q = 1 / (1 + Real.exp (h x)) := by
      rw [hq]
      have : Real.exp (-h x) * Real.exp (h x) = 1 := by
        rw [← Real.exp_add, show -h x + h x = 0 by ring, Real.exp_zero]
      field_simp
      nlinarith [Real.exp_pos (h x), Real.exp_pos (-h x)]
    have hq1 : q < 1 := by
      have : 0 < 1 - q := by rw [h1q]; positivity
      linarith
    have hpin := bernoulli_relative_entropy_pinsker (η x) q ⟨h0, h1⟩ ⟨hq0, hq1⟩
    have hkl : bernoulliRelativeEntropy (η x) q =
        η x * Real.log (η x * (1 + Real.exp (-h x))) +
          (1 - η x) * Real.log ((1 - η x) * (1 + Real.exp (h x))) := by
      unfold bernoulliRelativeEntropy
      rw [h1q, hq, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one]
    have hid : PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x) -
        (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) =
        (η x * Real.log (η x * (1 + Real.exp (-h x))) +
          (1 - η x) * Real.log ((1 - η x) * (1 + Real.exp (h x)))) / Real.log 2 := by
      simp only [PhiLossPointwise, Real.logb]
      rw [lkl_mul_log_mul _ _ p1, lkl_mul_log_mul _ _ p2]
      ring
    rw [hid, ← hkl, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2pos]
    exact hpin
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hg_int : Integrable
      (fun x => -(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) DX := by
    refine Integrable.of_bound (by simp only [Real.logb]; fun_prop : Measurable _).aestronglyMeasurable 4
      (Filter.Eventually.of_forall ?_)
    intro x
    obtain ⟨h0, h1⟩ := hη x
    have b1 := lkl_negMulLog_le (η x) h0 h1
    have b2 := lkl_negMulLog_le (1 - η x) (by linarith) (by linarith)
    simp only [Real.logb]
    rw [show -(η x * (Real.log (η x) / Real.log 2)) - (1 - η x) * (Real.log (1 - η x) / Real.log 2)
      = -(η x * Real.log (η x) + (1 - η x) * Real.log (1 - η x)) / Real.log 2 by ring,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by linarith : (0:ℝ) < Real.log 2),
      div_le_iff₀ (by linarith)]
    have := abs_add_le (η x * Real.log (η x)) ((1 - η x) * Real.log (1 - η x))
    linarith
  have hsq_int : Integrable (fun x => (η x - 1 / (1 + Real.exp (-h x))) ^ 2) DX := by
    refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall ?_)
    intro x
    obtain ⟨h0, h1⟩ := hη x
    have p1 : 0 < 1 + Real.exp (-h x) := by positivity
    have hq0 : 0 < 1 / (1 + Real.exp (-h x)) := by positivity
    have hq1 : 1 / (1 + Real.exp (-h x)) ≤ 1 := by
      rw [div_le_one p1]; linarith [Real.exp_pos (-h x)]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  unfold ExpectedPhiLoss
  rw [← integral_sub hh_int hg_int, ← integral_const_mul]
  exact integral_mono (hsq_int.const_mul _) (hh_int.sub hg_int) hpt
