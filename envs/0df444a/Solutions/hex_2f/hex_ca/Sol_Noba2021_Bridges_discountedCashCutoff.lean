-- Prove2me | solution 1 for Noba2021.Bridges.discountedCashCutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:51:34.959195+00:00
-- url     : https://prove2.me/submissions/bc6b9ed7-9584-4e28-a3d6-bd3f4cea8291

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Function Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 ≤ q)
    (s : ℝ≥0) (e : ℝ) (hb : ∀ t, A t ≤ e) :
    ENNReal.ofReal (Real.exp (-q*(s:ℝ))) * ENNReal.ofReal (A s) ≤ discountedIntegral q A ∧
    ((∀ t < s, A t = 0) →
      discountedIntegral q A ≤ ENNReal.ofReal (Real.exp (-q*(s:ℝ))) * ENNReal.ofReal e) := by
  obtain ⟨B,hB0,hBA,hμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm h0 hr
  have hlim : Tendsto B atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0:ℝ)).mono (fun t ht => (hB0 t ht).symm))
  let C := ENNReal.ofReal (Real.exp (-q*(s:ℝ)))
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  have hMeasure : B.measure (Iic (s:ℝ)) = ENNReal.ofReal (A s) := by
    rw [B.measure_Iic hlim,sub_zero,hBA]
  change C * ENNReal.ofReal (A s) ≤ (∫⁻ t, f t ∂(pathMeasure A)) ∧ _
  rw [← hμ]
  constructor
  · calc
      _ = ∫⁻ _ in Iic (s:ℝ), C ∂B.measure := by
        rw [lintegral_const, Measure.restrict_apply_univ,hMeasure]
      _ ≤ ∫⁻ t in Iic (s:ℝ), f t ∂B.measure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hq)))
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  · intro hn
    have hz : ∀ t < (s:ℝ), B t = 0 := by
      intro t ht
      rcases lt_or_ge t 0 with h | h
      · exact hB0 t h
      · have ht' : t.toNNReal < s := by
          exact_mod_cast (show (t.toNNReal:ℝ) < (s:ℝ) by rwa [Real.coe_toNNReal _ h])
        simpa only [Real.coe_toNNReal _ h,hn _ ht'] using hBA t.toNNReal
    have hleft : leftLim B (s:ℝ) = 0 := by
      apply tendsto_nhds_unique (B.mono.tendsto_leftLim _)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hz t ht).symm
    have hnull : B.measure (Iio (s:ℝ)) = 0 := by rw [B.measure_Iio hlim,hleft,sub_self,ENNReal.ofReal_zero]
    have htotal : B.measure univ ≤ ENNReal.ofReal e := by
      let S (n : ℕ) := Iic (n:ℝ)
      have hS : Monotone S := fun i j h => Iic_subset_Iic.mpr (by exact_mod_cast h)
      have heq : (⋃ n, S n) = univ := by
        ext t; simpa only [mem_iUnion,mem_Iic,mem_univ,iff_true,S] using exists_nat_ge t
      rw [← heq,hS.measure_iUnion]
      apply iSup_le
      intro n
      change B.measure (Iic (n:ℝ)) ≤ _
      have hbn := hBA (n:ℝ≥0)
      rw [NNReal.coe_natCast] at hbn
      rw [B.measure_Iic hlim,sub_zero,hbn]
      exact ENNReal.ofReal_le_ofReal (hb _)
    change (∫⁻ t, f t ∂(pathMeasure A)) ≤ C * ENNReal.ofReal e
    rw [← hμ]
    rw [← lintegral_add_compl f measurableSet_Ici,compl_Ici,Measure.restrict_eq_zero.mpr hnull,
      lintegral_zero_measure,add_zero]
    calc
      _ ≤ ∫⁻ _ in Ici (s:ℝ), C ∂B.measure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hq)))
      _ ≤ _ := by
        rw [lintegral_const,Measure.restrict_apply_univ]
        exact mul_le_mul_of_nonneg_left ((measure_mono (subset_univ _)).trans htotal) (show (0:ℝ≥0∞) ≤ C from bot_le)
