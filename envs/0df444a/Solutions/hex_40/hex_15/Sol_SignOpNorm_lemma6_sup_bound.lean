-- Prove2me | solution 1 for SignOpNorm.lemma6_sup_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:10:17.997608+00:00
-- url     : https://prove2.me/submissions/89816516-f926-4732-b99e-2225bed794e5

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

open SignOpNorm in
theorem solution (f : ℝ → ℝ) (hf : ContinuousOn f I) (a : ℝ)
    (ha : ∀ x ∈ I, |f x| ≤ a) :
    J f ≤ 2 * a ∧ (J f = 2 * a → a = 0) := by
  have hI0 : Set.Icc (0:ℝ) 1 ⊆ I := Set.Icc_subset_Icc (by norm_num) le_rfl
  have hI1 : Set.Icc (-1:ℝ) 0 ⊆ I := Set.Icc_subset_Icc le_rfl (by norm_num)
  have hc0 : ContinuousOn f (Set.Icc 0 1) := hf.mono hI0
  have hc1 : ContinuousOn (fun x => -f x) (Set.Icc (-1) 0) := (hf.mono hI1).neg
  have hi0 : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hc0.intervalIntegrable_of_Icc (by norm_num)
  have hi1 : IntervalIntegrable (fun x => -f x) MeasureTheory.volume (-1) 0 :=
    hc1.intervalIntegrable_of_Icc (by norm_num)
  have e0 : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (0:ℝ) 1 → Real.sign x * f x = f x := by
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [Real.sign_of_pos hx.1, one_mul]
  have e1 : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc (-1:ℝ) 0 → Real.sign x * f x = -f x := by
    filter_upwards [MeasureTheory.volume.ae_ne (0:ℝ)] with x hx0 hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [Real.sign_of_neg (lt_of_le_of_ne hx.2 hx0), neg_one_mul]
  have hi0' : IntervalIntegrable (fun x => Real.sign x * f x) MeasureTheory.volume 0 1 :=
    hi0.congr_ae (by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [e0] with x hx h; exact (hx h).symm)
  have hi1' : IntervalIntegrable (fun x => Real.sign x * f x) MeasureTheory.volume (-1) 0 :=
    hi1.congr_ae (by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [e1] with x hx h; exact (hx h).symm)
  have hsplit : J f = (∫ x in (-1:ℝ)..0, -f x) + ∫ x in (0:ℝ)..1, f x := by
    unfold J
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1' hi0',
      intervalIntegral.integral_congr_ae e1, intervalIntegral.integral_congr_ae e0]
  have hb0 : (∫ x in (0:ℝ)..1, f x) ≤ a := by
    have := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi0
      (intervalIntegrable_const (c := a)) (fun x hx => (le_abs_self _).trans (ha x (hI0 hx)))
    simpa using this
  have hb1 : (∫ x in (-1:ℝ)..0, -f x) ≤ a := by
    have := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 0) hi1
      (intervalIntegrable_const (c := a)) (fun x hx => (neg_le_abs _).trans (ha x (hI1 hx)))
    simpa using this
  refine ⟨by rw [hsplit]; linarith, fun hJ => ?_⟩
  by_contra hne
  have h0 := ha 0 (by norm_num)
  rcases lt_or_eq_of_le ((le_abs_self (f 0)).trans h0) with hlt | heq
  · have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (0:ℝ) < 1) hc0 continuousOn_const
      (fun x hx => (le_abs_self _).trans (ha x (hI0 (Set.Ioc_subset_Icc_self hx))))
      ⟨0, by norm_num, hlt⟩
    simp at this
    rw [hsplit] at hJ; linarith
  · have hlt : -f 0 < a := by
      rcases le_or_gt 0 a with h | h
      · rw [← heq]; rcases lt_or_eq_of_le h with h' | h'
        · rw [heq]; linarith
        · exact absurd h'.symm hne
      · linarith [abs_nonneg (f 0)]
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (-1:ℝ) < 0) hc1 continuousOn_const
      (fun x hx => (neg_le_abs _).trans (ha x (hI1 (Set.Ioc_subset_Icc_self hx))))
      ⟨0, by norm_num, hlt⟩
    simp at this
    rw [hsplit] at hJ; rw [intervalIntegral.integral_neg] at hJ hb1; linarith
