-- Prove2me | solution 1 for RefractedLevy2010.Bridges.discountedClockBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:52:28.75643+00:00
-- url     : https://prove2.me/submissions/32d1a1e8-c588-48dc-9dbe-4a0d3e3053f8

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section

theorem solution (q : ℝ) (hq : 0 < q) (T : ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ),
      if ENNReal.ofReal t < T then ENNReal.ofReal (Real.exp (-q*t)) else 0) =
    ENNReal.ofReal ((1-(if T < ⊤ then Real.exp (-q*T.toReal) else 0))/q) := by
  let F (t : ℝ) := Real.exp (-q*t)
  have hFi (t : ℝ) : IntegrableOn F (Ioi t) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) t
  have hFE (t : ℝ) : (∫ z in Ioi t,F z) = Real.exp (-q*t)/q := by
    rw [show (∫ z in Ioi t,F z) = ∫ z in Ioi t,Real.exp (-q*z) from rfl,
      integral_exp_mul_Ioi (neg_neg_of_pos hq),neg_div_neg_eq]
  by_cases hT : T = ⊤
  · subst T
    simp only [ENNReal.ofReal_lt_top,if_true,lt_self_iff_false,if_false,sub_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi 0)
      (Eventually.of_forall fun z => (Real.exp_pos _).le),hFE, mul_zero,Real.exp_zero]
  · let a := T.toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hUnion : Ioc (0 : ℝ) a ∪ Ioi a = Ioi 0 := by
      ext z
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (H|H); exact H.1; exact ha.trans_lt H
      · intro H
        by_cases hz : z ≤ a
        · exact Or.inl ⟨H,hz⟩
        · exact Or.inr (lt_of_not_ge hz)
    have hDis : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
      disjoint_left.mpr fun _ H H' => H'.not_ge H.2
    have he : (∫ z in Ioo (0 : ℝ) a,F z) = (1-Real.exp (-q*a))/q := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
      have h := setIntegral_union hDis measurableSet_Ioi ((hFi 0).mono_set Ioc_subset_Ioi_self) (hFi a)
      rw [hUnion,hFE,hFE,mul_zero,Real.exp_zero] at h
      rw [sub_div,h]
      ring
    have hEq : (∫⁻ t in Ioi (0 : ℝ),
        if ENNReal.ofReal t < T then ENNReal.ofReal (F t) else 0) =
        ∫⁻ t in Ioo 0 a, ENNReal.ofReal (F t) := by
      have hD : Iio a ∩ Ioi 0 = Ioo 0 a := by ext z; simp [and_comm]
      rw [← hD,← Measure.restrict_restrict measurableSet_Iio,← lintegral_indicator measurableSet_Iio]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
      have hLt : ENNReal.ofReal t < T ↔ t < a := by
        rw [← ENNReal.ofReal_toReal hT]
        by_cases h : 0 < a
        · exact ENNReal.ofReal_lt_ofReal_iff h
        · have hz : a = 0 := le_antisymm (le_of_not_gt h) ha
          change ENNReal.ofReal t < ENNReal.ofReal a ↔ t < a
          rw [hz,ENNReal.ofReal_zero]
          exact ⟨fun H => False.elim (not_lt_zero H),fun H => False.elim ((show 0 < t from ht).not_ge H.le)⟩
      by_cases h : t < a
      · rw [if_pos (hLt.mpr h),indicator_of_mem (show t ∈ Iio a from h)]
      · rw [if_neg (fun H => h (hLt.mp H)),indicator_of_notMem (show t ∉ Iio a from h)]
    change (∫⁻ t in Ioi (0 : ℝ), if ENNReal.ofReal t < T then ENNReal.ofReal (F t) else 0) = _
    rw [hEq,← ofReal_integral_eq_lintegral_ofReal ((hFi 0).mono_set Ioo_subset_Ioi_self)
      (Eventually.of_forall fun z => (Real.exp_pos _).le),he,if_pos (lt_top_iff_ne_top.mpr hT)]
