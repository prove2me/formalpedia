-- Prove2me | solution 1 for ConvBoundsQA.eq_13
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:48:31.276148+00:00
-- url     : https://prove2.me/submissions/a38d8101-2200-4263-979a-2ae99c7ced62

import Mathlib
import Definitions.hex_c1.hex_85.Def_ConvBoundsQA_qPlus
import Definitions.hex_a1.hex_55.Def_ConvBoundsQA_R
import Definitions.hex_2b.hex_cb.Def_ConvBoundsQA_tailDist

open MeasureTheory Filter Topology ProbabilityTheory

open ConvBoundsQA

lemma e13_qPlus_mono (μ : Measure ℝ) {t t' : ℝ} (h : t ≤ t') : qPlus t μ ≤ qPlus t' μ := by
  unfold qPlus
  apply sInf_le_sInf
  apply Set.image_mono
  intro x hx
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hx

lemma e13_g_meas (μ : Measure ℝ) : Measurable (fun u : ℝ => qPlus (1 - u) μ) := by
  have : Antitone (fun u : ℝ => qPlus (1 - u) μ) := fun a b hab => e13_qPlus_mono μ (by linarith)
  exact this.measurable

lemma e13_tail_Iic (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (ht0 : 0 ≤ t) (x : ℝ) :
    tailDist μ t (Set.Iic x) = ENNReal.ofReal (max (cdf μ x - t) 0 / max (1 - t) 0) := by
  have hφ : Continuous (fun y : ℝ => max (y - t) 0 / max (1 - t) 0) := by fun_prop
  have h0 : Tendsto (tailCdf μ t) atBot (𝓝 0) := by
    have := (hφ.tendsto 0).comp (tendsto_cdf_atBot μ)
    have hz : max ((0 : ℝ) - t) 0 / max (1 - t) 0 = 0 := by
      rw [max_eq_right (by linarith)]; simp
    rw [hz] at this
    exact this
  unfold tailDist
  rw [StieltjesFunction.measure_Iic _ h0, sub_zero]
  rfl

lemma e13_qPlus_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (v : ℝ) (hv : 0 ≤ v) : qPlus v (tailDist μ t) = qPlus (t + (1 - t) * v) μ := by
  unfold qPlus
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [e13_tail_Iic μ t ht0, ← ofReal_cdf μ x, max_eq_left (show (0 : ℝ) ≤ 1 - t by linarith),
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hv,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by nlinarith), lt_div_iff₀ (by linarith)]
  have hk : 0 ≤ v * (1 - t) := by nlinarith
  constructor
  · intro h
    rcases le_total (cdf μ x - t) 0 with h' | h'
    · rw [max_eq_right h'] at h; linarith
    · rw [max_eq_left h'] at h; linarith
  · intro h
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

lemma e13_qMinus_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (u : ℝ) (hu : 0 < u) : qMinus u (tailDist μ t) = qMinus (t + (1 - t) * u) μ := by
  unfold qMinus
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq]
  have hk : 0 < u * (1 - t) := by nlinarith
  rw [e13_tail_Iic μ t ht0, ← ofReal_cdf μ x, max_eq_left (show (0 : ℝ) ≤ 1 - t by linarith),
    ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_le_ofReal_iff (cdf_nonneg μ x), le_div_iff₀ (by linarith)]
  constructor
  · intro h
    rcases le_total (cdf μ x - t) 0 with h' | h'
    · rw [max_eq_right h'] at h; linarith
    · rw [max_eq_left h'] at h; linarith
  · intro h
    exact le_trans (by linarith) (le_max_left _ _)

lemma e13_cov (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (Φ : EReal → ENNReal) (hΦ : Measurable Φ) (β α : ℝ) (hβ : 0 ≤ β) (hα : β + α ≤ 1) :
    ∫⁻ u in Set.Icc β (β + α), Φ (qPlus (1 - u) (tailDist μ t)) =
      ENNReal.ofReal (1 - t)⁻¹ *
        ∫⁻ w in Set.Icc ((1 - t) * β) ((1 - t) * β + (1 - t) * α), Φ (qPlus (1 - w) μ) := by
  have hk : 0 < 1 - t := by linarith
  have hG : Measurable (fun w : ℝ => Φ (qPlus (1 - w) μ)) := hΦ.comp (e13_g_meas μ)
  have h1 : ∫⁻ u in Set.Icc β (β + α), Φ (qPlus (1 - u) (tailDist μ t)) =
      ∫⁻ u in Set.Icc β (β + α), Φ (qPlus (1 - (1 - t) * u) μ) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp only
    rw [e13_qPlus_tail μ t ht0 ht1 (1 - u) (by linarith [hu.2])]
    congr 2
    ring
  rw [h1, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  have hmap := Real.map_volume_mul_left (ne_of_gt hk)
  have h2 : ∫⁻ w, (Set.Icc ((1 - t) * β) ((1 - t) * β + (1 - t) * α)).indicator
      (fun w => Φ (qPlus (1 - w) μ)) w ∂(Measure.map (fun x => (1 - t) * x) volume) =
      ∫⁻ u, (Set.Icc ((1 - t) * β) ((1 - t) * β + (1 - t) * α)).indicator
      (fun w => Φ (qPlus (1 - w) μ)) ((1 - t) * u) :=
    lintegral_map (hG.indicator measurableSet_Icc) (by fun_prop)
  rw [hmap, lintegral_smul_measure, abs_of_pos (inv_pos.mpr hk)] at h2
  rw [smul_eq_mul] at h2
  rw [h2]
  congr 1
  funext u
  have hiff : (1 - t) * u ∈ Set.Icc ((1 - t) * β) ((1 - t) * β + (1 - t) * α) ↔
      u ∈ Set.Icc β (β + α) := by
    simp only [Set.mem_Icc]
    rw [← mul_add, mul_le_mul_iff_right₀ hk, mul_le_mul_iff_right₀ hk]
  by_cases hu : u ∈ Set.Icc β (β + α)
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mpr hu)]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h => hu (hiff.mp h))]

lemma e13_mul_sub (c : ℝ) (hc : 0 < c) (x y : ENNReal) :
    ((c : ℝ) : EReal) * ((x : EReal) - (y : EReal)) =
      ((ENNReal.ofReal c * x : ENNReal) : EReal) - ((ENNReal.ofReal c * y : ENNReal) : EReal) := by
  have hcc : ((ENNReal.ofReal c : ENNReal) : EReal) = (c : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hc.le]
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, hcc]
  have hcpos : (0 : EReal) < (c : EReal) := by exact_mod_cast hc
  induction x using ENNReal.recTopCoe with
  | top =>
    induction y using ENNReal.recTopCoe with
    | top => simp [EReal.mul_top_of_pos hcpos, EReal.mul_bot_of_pos hcpos]
    | coe y =>
      have : ((y : ENNReal) : EReal) = ((y : ℝ) : EReal) := rfl
      rw [this, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.mul_top_of_pos hcpos,
        ← EReal.coe_mul, EReal.top_sub_coe]
  | coe x =>
    have hx : ((x : ENNReal) : EReal) = ((x : ℝ) : EReal) := rfl
    induction y using ENNReal.recTopCoe with
    | top =>
      rw [hx, EReal.coe_ennreal_top, EReal.sub_top, EReal.mul_bot_of_pos hcpos,
        EReal.mul_top_of_pos hcpos, ← EReal.coe_mul, EReal.sub_top]
    | coe y =>
      have hy : ((y : ENNReal) : EReal) = ((y : ℝ) : EReal) := rfl
      rw [hx, hy, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_sub, mul_sub]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∀ β α : ℝ, 0 ≤ β → β < β + α → β + α ≤ 1 →
        R β α (tailDist μ t) = R ((1 - t) * β) ((1 - t) * α) μ) ∧
      (∀ u ∈ Set.Ioc (0 : ℝ) 1, qMinus u (tailDist μ t) = qMinus (t + (1 - t) * u) μ) := by
  have hk : 0 < 1 - t := by linarith
  constructor
  · intro β α hβ hα hβα
    have hα0 : 0 < α := by linarith
    have hP : RPos β α (tailDist μ t) =
        ENNReal.ofReal (1 - t)⁻¹ * RPos ((1 - t) * β) ((1 - t) * α) μ :=
      e13_cov μ t ht0 ht1 (fun x => x.toENNReal) measurable_ereal_toENNReal β α hβ hβα
    have hN : RNeg β α (tailDist μ t) =
        ENNReal.ofReal (1 - t)⁻¹ * RNeg ((1 - t) * β) ((1 - t) * α) μ :=
      e13_cov μ t ht0 ht1 (fun x => (-x).toENNReal)
        (measurable_ereal_toENNReal.comp continuous_neg.measurable) β α hβ hβα
    unfold R
    rw [hP, hN, ← e13_mul_sub _ (inv_pos.mpr hk), ← mul_assoc, ← EReal.coe_mul]
    congr 2
    rw [mul_inv, mul_comm]
  · intro u hu
    exact e13_qMinus_tail μ t ht0 ht1 u hu.1
