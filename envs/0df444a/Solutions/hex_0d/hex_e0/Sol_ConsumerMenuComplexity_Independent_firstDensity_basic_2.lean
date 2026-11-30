-- Prove2me | solution 2 for ConsumerMenuComplexity.Independent.firstDensity_basic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:55:56.804805+00:00
-- url     : https://prove2.me/submissions/94bcbbf5-8de6-4830-96b0-d5dedd5080ef

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace DensAux
open Real

lemma raw_pos_eq (v : ℝ) (hv : 0 < v) :
    rawDensity v = exp (-v) * (if v ≤ 2 then sqrt ((v + 2) / v) else sqrt 2) := by
  simp [rawDensity, hv]

lemma raw_nonpos (v : ℝ) (hv : v ≤ 0) : rawDensity v = 0 := by
  simp [rawDensity, not_lt.2 hv]

lemma raw_nonneg (v : ℝ) : 0 ≤ rawDensity v := by
  unfold rawDensity; split_ifs <;> positivity

lemma raw_pos (v : ℝ) (hv : 0 < v) : 0 < rawDensity v := by
  rw [raw_pos_eq v hv]
  split_ifs with h
  · exact mul_pos (exp_pos _) (Real.sqrt_pos.2 (by positivity))
  · exact mul_pos (exp_pos _) (Real.sqrt_pos.2 (by norm_num))

lemma measurable_raw : Measurable rawDensity := by
  unfold rawDensity
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  refine (by fun_prop : Measurable fun v : ℝ => exp (-v)).mul ?_
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

lemma sqrt_le_two {x : ℝ} (hx : x ≤ 4) : sqrt x ≤ 2 := by
  calc sqrt x ≤ sqrt 4 := Real.sqrt_le_sqrt hx
    _ = 2 := by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma rpow_half_sub_one {v : ℝ} (hv : 0 < v) : v ^ ((1/2 : ℝ) - 1) = 1 / sqrt v := by
  rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num, Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow, one_div]

lemma rpow_three_half_sub_one {v : ℝ} (hv : 0 < v) : v ^ ((3/2 : ℝ) - 1) = sqrt v := by
  rw [show (3/2 : ℝ) - 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]

lemma raw_bound (v : ℝ) (hv : 0 < v) :
    rawDensity v ≤ 2 * (exp (-v) * v ^ ((1/2 : ℝ) - 1)) + 2 * (exp (-v) * v ^ ((1 : ℝ) - 1)) := by
  rw [raw_pos_eq v hv, rpow_half_sub_one hv]
  have he := exp_pos (-v)
  have hs := Real.sqrt_pos.2 hv
  have h1 : (0:ℝ) ≤ 2 * (exp (-v) * v ^ ((1 : ℝ) - 1)) := by positivity
  have h2 : (0:ℝ) ≤ 2 * (exp (-v) * (1 / sqrt v)) := by positivity
  split_ifs with h
  · rw [Real.sqrt_div (by linarith)]
    have : sqrt (v + 2) / sqrt v ≤ 2 * (1 / sqrt v) := by
      have h4 := sqrt_le_two (x := v + 2) (by linarith)
      have hp : 0 < 1 / sqrt v := by positivity
      calc sqrt (v + 2) / sqrt v = sqrt (v + 2) * (1 / sqrt v) := by ring
        _ ≤ 2 * (1 / sqrt v) := mul_le_mul_of_nonneg_right h4 hp.le
    have := mul_le_mul_of_nonneg_left this he.le
    have e : rexp (-v) * (2 * (1 / sqrt v)) = 2 * (rexp (-v) * (1 / sqrt v)) := by ring
    refine le_trans this ?_
    rw [e]
    exact le_add_of_nonneg_right h1
  · have : sqrt 2 ≤ 2 := sqrt_le_two (by norm_num)
    simp only [sub_self, Real.rpow_zero, mul_one]
    nlinarith

lemma mean_bound (v : ℝ) (hv : 0 < v) :
    v * rawDensity v ≤
      2 * (exp (-v) * v ^ ((3/2 : ℝ) - 1)) + 2 * (exp (-v) * v ^ ((2 : ℝ) - 1)) := by
  rw [raw_pos_eq v hv, rpow_three_half_sub_one hv]
  have he := exp_pos (-v)
  have hs := Real.sqrt_pos.2 hv
  have h1 : (0:ℝ) ≤ 2 * (exp (-v) * v ^ ((2 : ℝ) - 1)) := by positivity
  have h2 : (0:ℝ) ≤ 2 * (exp (-v) * sqrt v) := by positivity
  split_ifs with h
  · rw [Real.sqrt_div (by linarith)]
    have e : v * (sqrt (v + 2) / sqrt v) = sqrt v * sqrt (v + 2) := by
      calc v * (sqrt (v + 2) / sqrt v) = (sqrt v * sqrt v) * (sqrt (v + 2) / sqrt v) := by
            rw [Real.mul_self_sqrt hv.le]
        _ = sqrt v * sqrt (v + 2) := by field_simp
    have : sqrt v * sqrt (v + 2) ≤ sqrt v * 2 :=
      mul_le_mul_of_nonneg_left (sqrt_le_two (by linarith)) hs.le
    calc v * (exp (-v) * (sqrt (v + 2) / sqrt v)) = exp (-v) * (v * (sqrt (v + 2) / sqrt v)) := by ring
      _ ≤ exp (-v) * (sqrt v * 2) := by rw [e]; exact mul_le_mul_of_nonneg_left this he.le
      _ ≤ _ := by nlinarith
  · have : sqrt 2 ≤ 2 := sqrt_le_two (by norm_num)
    simp only [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    nlinarith [mul_pos he hv]

lemma integrableOn_raw : IntegrableOn rawDensity (Set.Ioi 0) := by
  have hg : IntegrableOn (fun v : ℝ => 2 * (exp (-v) * v ^ ((1/2 : ℝ) - 1)) +
      2 * (exp (-v) * v ^ ((1 : ℝ) - 1))) (Set.Ioi 0) :=
    ((GammaIntegral_convergent (by norm_num : (0:ℝ) < 1/2)).const_mul 2).add
      ((GammaIntegral_convergent one_pos).const_mul 2)
  refine Integrable.mono' hg measurable_raw.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (raw_nonneg v)]
  exact raw_bound v hv

lemma integrable_raw : Integrable rawDensity :=
  integrableOn_raw.integrable_of_forall_notMem_eq_zero
    (fun x hx => raw_nonpos x (not_lt.1 hx))

lemma integrableOn_mean : IntegrableOn (fun v => v * rawDensity v) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun v : ℝ => 2 * (exp (-v) * v ^ ((3/2 : ℝ) - 1)) +
      2 * (exp (-v) * v ^ ((2 : ℝ) - 1))) (Set.Ioi 0) :=
    ((GammaIntegral_convergent (by norm_num : (0:ℝ) < 3/2)).const_mul 2).add
      ((GammaIntegral_convergent two_pos).const_mul 2)
  refine Integrable.mono' hg (measurable_id.mul measurable_raw).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt hv) (raw_nonneg v))]
  exact mean_bound v hv

lemma integral_raw_pos : 0 < ∫ v : ℝ, rawDensity v := by
  rw [integral_pos_iff_support_of_nonneg (fun v => raw_nonneg v) integrable_raw]
  have hsub : Set.Ioi (0:ℝ) ⊆ Function.support rawDensity :=
    fun v hv => (raw_pos v hv).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

lemma normalizer_pos : 0 < normalizer := inv_pos.2 integral_raw_pos

lemma firstDensity_nonneg (v : ℝ) : 0 ≤ firstDensity v :=
  mul_nonneg normalizer_pos.le (raw_nonneg v)

lemma firstDensity_pos (v : ℝ) (hv : 0 < v) : 0 < firstDensity v :=
  mul_pos normalizer_pos (raw_pos v hv)

lemma isDensity_first : IsDensity firstDensity := by
  refine ⟨measurable_const.mul measurable_raw, firstDensity_nonneg, fun v hv => ?_, ?_⟩
  · simp [firstDensity, raw_nonpos v hv]
  · have hI : Integrable firstDensity := integrable_raw.const_mul normalizer
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ firstDensity_nonneg)]
    simp only [firstDensity]
    rw [integral_const_mul, normalizer, inv_mul_cancel₀ integral_raw_pos.ne', ENNReal.ofReal_one]

lemma mean_first : Integrable (fun v : ℝ≥0 => (v : ℝ)) firstLaw := by
  unfold firstLaw densityLaw
  rw [integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
  change Integrable _ (volume.withDensity fun v => ((firstDensity v).toNNReal : ℝ≥0∞))
  rw [integrable_withDensity_iff_integrable_smul isDensity_first.1.real_toNNReal]
  have hon : IntegrableOn (fun v => normalizer * (v * rawDensity v)) (Set.Ioi 0) :=
    integrableOn_mean.const_mul _
  refine (hon.congr_fun (fun v hv => ?_) measurableSet_Ioi).integrable_of_forall_notMem_eq_zero
    (fun v hv => ?_)
  · simp only [Function.comp, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (firstDensity_nonneg v), Real.coe_toNNReal _ (le_of_lt (Set.mem_Ioi.1 hv))]
    simp only [firstDensity]
    ring
  · have hv' : v ≤ 0 := not_lt.1 hv
    simp [firstDensity, raw_nonpos v hv']

lemma mean_uniform : Integrable (fun v : ℝ≥0 => (v : ℝ)) uniformLaw := by
  unfold uniformLaw
  rw [integrable_map_measure (by fun_prop) measurable_real_toNNReal.aemeasurable]
  exact ((NNReal.continuous_coe.comp continuous_real_toNNReal).integrableOn_Icc).mono_set
    Set.Ioo_subset_Icc_self

end DensAux
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.DensAux

theorem solution :
    Integrable rawDensity ∧ 0 < (∫ v : ℝ, rawDensity v) ∧ IsDensity firstDensity ∧
    IsProbabilityMeasure firstLaw ∧ IsProbabilityMeasure uniformLaw ∧
    Integrable (fun v : ℝ≥0 => (v : ℝ)) firstLaw ∧
    Integrable (fun v : ℝ≥0 => (v : ℝ)) uniformLaw ∧
    (∀ v : ℝ, 0 < v → 0 < firstDensity v) :=
  ⟨integrable_raw, integral_raw_pos, isDensity_first,
    Basics.densityLaw_isProb _ isDensity_first, Basics.uniformLaw_isProb, mean_first,
    mean_uniform, firstDensity_pos⟩
