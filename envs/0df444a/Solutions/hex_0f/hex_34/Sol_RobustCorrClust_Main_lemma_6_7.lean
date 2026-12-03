-- Prove2me | solution 1 for RobustCorrClust.Main.lemma_6_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T23:06:49.53048+00:00
-- url     : https://prove2.me/submissions/4c50f4da-fc50-4fbf-833a-00376e582dd0

import Mathlib
import Definitions.hex_b8.hex_e2.Def_RobustCorrClust_Main_Threshold

open MeasureTheory Set

namespace RobustCorrClust.Main.L67

/-- Lower set: `u₁ + u₂ ≤ 2y` inside the unit square. -/
lemma set0_eq (y : ℝ) :
    {p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (if (p.1 + p.2) / 2 ≤ y then (1 : ℝ) else 0) ≠ 0} =
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * y} := by
  ext p
  simp only [mem_setOf_eq, mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra h
    rw [if_neg (by intro h'; apply h; linarith)] at h2
    exact h2 rfl
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [if_pos (by linarith)]
    norm_num

lemma set1_eq (y : ℝ) :
    {p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      (if (p.1 + p.2) / 2 ≤ y then (1 : ℝ) else 0) ≠ 1} =
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * y} := by
  ext p
  simp only [mem_setOf_eq, mem_diff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro h
    rw [if_pos (by linarith)] at h2
    exact h2 rfl
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [if_neg (by intro h'; apply h2; linarith)]
    norm_num

lemma meas_le (y : ℝ) : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * y} :=
  measurableSet_le (by fun_prop) measurable_const

lemma vol_sq : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- Section of the lower set. -/
lemma section_eq (y x : ℝ) :
    volume (Prod.mk x ⁻¹' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * y}))
      = (Icc (0 : ℝ) 1).indicator
          (fun x => ENNReal.ofReal (max 0 (min 1 (2 * y - x)))) x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hx]
    have : Prod.mk x ⁻¹' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * y})
        = Icc 0 (min 1 (2 * y - x)) := by
      ext t
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_setOf_eq, mem_Icc, le_min_iff]
      constructor
      · rintro ⟨⟨-, h1, h2⟩, h3⟩; exact ⟨h1, h2, by linarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨hx, h1, h2⟩, by linarith⟩
    rw [this, Real.volume_Icc, sub_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero]
    simp
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * y})
        = ∅ := by
      ext t
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h, -⟩, -⟩; exact hx h
    rw [this, measure_empty]

/-- The clamp integral `G(s) = ∫₀¹ clamp(s - x)`. -/
noncomputable def G (y : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, max 0 (min 1 (2 * y - x))

lemma cont (y : ℝ) : Continuous (fun x : ℝ => max 0 (min 1 (2 * y - x))) := by fun_prop

lemma vol0 (y : ℝ) :
    (volume ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * y})).toReal
      = G y := by
  have hm : MeasurableSet ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * y}) :=
    (measurableSet_Icc.prod measurableSet_Icc).inter (meas_le y)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  simp_rw [section_eq]
  rw [lintegral_indicator measurableSet_Icc]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [ENNReal.toReal_ofReal]
    · rw [G, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    · exact setIntegral_nonneg measurableSet_Icc (fun x _ => le_max_left _ _)
  · exact (cont y).integrableOn_Icc
  · exact Filter.Eventually.of_forall (fun x => le_max_left _ _)

lemma thr0 (y : ℝ) : thrProb y 0 = G y := by
  rw [thrProb, set0_eq, vol0]

lemma thr1 (y : ℝ) : thrProb y 1 = 1 - G y := by
  have hm : MeasurableSet ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 2 * y}) :=
    (measurableSet_Icc.prod measurableSet_Icc).inter (meas_le y)
  rw [thrProb, set1_eq, ← diff_self_inter, measure_sdiff inter_subset_left hm.nullMeasurableSet
    ((measure_mono inter_subset_left).trans_lt (by rw [vol_sq]; exact ENNReal.one_lt_top)).ne, ENNReal.toReal_sub_of_le (measure_mono inter_subset_left)
    (by rw [vol_sq]; exact ENNReal.one_ne_top), vol_sq, vol0, ENNReal.toReal_one]

lemma int_lin (s a b : ℝ) : ∫ x in a..b, (s - x) = s * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]; ring

lemma G_neg (y : ℝ) (hy : y ≤ 0) : G y = 0 := by
  have : G y = ∫ x in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    rw [max_eq_left (min_le_of_right_le (by linarith [hx.1]))]
  rw [this]; simp

lemma G_big (y : ℝ) (hy : 1 ≤ y) : G y = 1 := by
  have : G y = ∫ x in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    rw [min_eq_left (by linarith [hx.2]), max_eq_right zero_le_one]
  rw [this]; simp

lemma G_low (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : G y = 2 * y ^ 2 := by
  have hc := (cont y)
  rw [G, ← intervalIntegral.integral_add_adjacent_intervals (b := 2 * y)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..(2 * y), max 0 (min 1 (2 * y - x)) = ∫ x in (0 : ℝ)..(2 * y), (2 * y - x) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le (by linarith)] at hx
    rw [min_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]
  have e2 : ∫ x in (2 * y)..1, max 0 (min 1 (2 * y - x)) = ∫ x in (2 * y)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le (by linarith)] at hx
    rw [max_eq_left (min_le_of_right_le (by linarith [hx.1]))]
  rw [e1, e2, int_lin]; simp; ring

lemma G_high (y : ℝ) (h0 : 1 / 2 ≤ y) (h1 : y ≤ 1) : G y = 1 - 2 * (1 - y) ^ 2 := by
  have hc := (cont y)
  rw [G, ← intervalIntegral.integral_add_adjacent_intervals (b := 2 * y - 1)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in (0 : ℝ)..(2 * y - 1), max 0 (min 1 (2 * y - x)) = ∫ x in (0 : ℝ)..(2 * y - 1), (1 : ℝ) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le (by linarith)] at hx
    rw [min_eq_left (by linarith [hx.2]), max_eq_right zero_le_one]
  have e2 : ∫ x in (2 * y - 1)..1, max 0 (min 1 (2 * y - x)) = ∫ x in (2 * y - 1)..1, (2 * y - x) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le (by linarith)] at hx
    rw [min_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]
  rw [e1, e2, int_lin]; simp; ring

lemma G_bounds (y : ℝ) : 0 ≤ G y ∧ G y ≤ 1 := by
  rcases le_or_gt y 0 with h | h
  · rw [G_neg y h]; norm_num
  rcases le_or_gt y (1 / 2) with h' | h'
  · rw [G_low y h.le h']; constructor <;> nlinarith
  rcases le_or_gt y 1 with h'' | h''
  · rw [G_high y h'.le h'']; constructor <;> nlinarith
  · rw [G_big y h''.le]; norm_num

lemma G_le (y : ℝ) : G y ≤ 2 * y ^ 2 := by
  rcases le_or_gt y 0 with h | h
  · rw [G_neg y h]; positivity
  rcases le_or_gt y (1 / 2) with h' | h'
  · rw [G_low y h.le h']
  rcases le_or_gt y 1 with h'' | h''
  · rw [G_high y h'.le h'']; nlinarith [sq_nonneg (2 * y - 1)]
  · rw [G_big y h''.le]; nlinarith

lemma G_ge (y : ℝ) : 1 - G y ≤ 2 * (1 - y) ^ 2 := by
  rcases le_or_gt y 0 with h | h
  · rw [G_neg y h]; nlinarith
  rcases le_or_gt y (1 / 2) with h' | h'
  · rw [G_low y h.le h']; nlinarith [sq_nonneg (2 * y - 1)]
  rcases le_or_gt y 1 with h'' | h''
  · rw [G_high y h'.le h'']; linarith
  · rw [G_big y h''.le]; nlinarith

lemma mixed01 (y β k : ℝ) (hβ : 1 ≤ β) (hk : k * (4 * β) = (β - 1) ^ 2) :
    β * (1 - G y) + G y ≤ (β + 1) * (y ^ 2 + (y - 1) ^ 2) + k := by
  have hk0 : 0 ≤ k := by nlinarith [sq_nonneg (β - 1)]
  rcases le_or_gt y 0 with h | h
  · rw [G_neg y h]; nlinarith
  rcases le_or_gt y (1 / 2) with h' | h'
  · rw [G_low y h.le h']; nlinarith [sq_nonneg (4 * β * y - β - 1)]
  rcases le_or_gt y 1 with h'' | h''
  · rw [G_high y h'.le h'']
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 * y - 1) (by linarith : (0:ℝ) ≤ β - 2 * (1 - y))]
  · rw [G_big y h''.le]; nlinarith

lemma mixed10 (y β k : ℝ) (hβ : 1 ≤ β) (hk : k * (4 * β) = (β - 1) ^ 2) :
    β * G y + (1 - G y) ≤ (β + 1) * ((y - 1) ^ 2 + y ^ 2) + k := by
  have hk0 : 0 ≤ k := by nlinarith [sq_nonneg (β - 1)]
  rcases le_or_gt y 0 with h | h
  · rw [G_neg y h]; nlinarith
  rcases le_or_gt y (1 / 2) with h' | h'
  · rw [G_low y h.le h']
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * y) (by linarith : (0:ℝ) ≤ β - 2 * y)]
  rcases le_or_gt y 1 with h'' | h''
  · rw [G_high y h'.le h'']; nlinarith [sq_nonneg (4 * β * (1 - y) - β - 1)]
  · rw [G_big y h''.le]; nlinarith

end RobustCorrClust.Main.L67

open RobustCorrClust.Main in
theorem solution (yhat a o β : ℝ) (ha : a = 0 ∨ a = 1) (ho : o = 0 ∨ o = 1) (hβ : 1 ≤ β) :
    β * thrProb yhat o + thrProb yhat a ≤
      (β + 1) * ((yhat - a) ^ 2 + (yhat - o) ^ 2) +
        ((β - 1) ^ 2 / (4 * β)) * (if a ≠ o then 1 else 0) := by
  have hk : (β - 1) ^ 2 / (4 * β) * (4 * β) = (β - 1) ^ 2 := by
    field_simp
  rcases ha with rfl | rfl <;> rcases ho with rfl | rfl
  · simp only [L67.thr0, ne_eq, not_true_eq_false, if_false, mul_zero, add_zero, sub_zero]
    nlinarith [L67.G_le yhat]
  · simp only [L67.thr0, L67.thr1, ne_eq, zero_ne_one, not_false_eq_true, if_true, mul_one,
      sub_zero]
    exact L67.mixed01 yhat β _ hβ hk
  · simp only [L67.thr0, L67.thr1, ne_eq, one_ne_zero, not_false_eq_true, if_true, mul_one,
      sub_zero]
    exact L67.mixed10 yhat β _ hβ hk
  · simp only [L67.thr1, ne_eq, not_true_eq_false, if_false, mul_zero, add_zero]
    have := L67.G_ge yhat
    nlinarith [sq_nonneg (yhat - 1)]
