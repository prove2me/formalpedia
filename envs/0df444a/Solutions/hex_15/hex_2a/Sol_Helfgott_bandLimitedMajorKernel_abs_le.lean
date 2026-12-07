-- Prove2me | solution 1 for Helfgott.bandLimitedMajorKernel_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T13:33:44.35378+00:00
-- url     : https://prove2.me/submissions/3404ec4c-8dfe-4cf4-9193-571f4d954bb1

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_6f.hex_29.Thm_Helfgott_majorKernel_abs_le
import Theorems.hex_04.hex_07.Thm_Helfgott_bandKernel_abs_le

open MeasureTheory
open Helfgott
open scoped BigOperators

theorem majorKernel_eq_zero {u : ℝ} (hu : 2 ≤ u) : majorKernel u = 0 := by
  unfold majorKernel
  by_cases h : u ∈ Set.Icc (0 : ℝ) 2
  · obtain ⟨h0, h2⟩ := h
    have : u = 2 := le_antisymm h2 hu
    subst this
    norm_num
  · rw [Set.indicator_of_notMem h]

theorem solution {H : ℝ} (hH : 0 ≤ H) {t : ℝ} (ht : 0 ≤ t) :
    |bandLimitedMajorKernel H t| ≤ 12 * H / Real.pi := by
  rcases ht.eq_or_lt with h0 | ht
  · subst h0
    have hz : majorKernel 0 = 0 := by
      unfold majorKernel
      rw [Set.indicator_of_mem (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 2)]
      norm_num
    have : bandLimitedMajorKernel H 0 = 0 := by
      unfold bandLimitedMajorKernel mellinConv
      simp only [zero_div, hz, mul_zero, zero_div]
      simp
    rw [this, abs_zero]
    positivity
  set K := 6 * (H / Real.pi) * t ^ 2 with hKdef
  have hK : 0 ≤ K := by positivity
  have ht2 : 0 < t / 2 := by positivity
  set g := (Set.Ioi (t / 2)).indicator fun y : ℝ => K * y ^ (-3 : ℝ) with hgdef
  have hgint : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num) ht2).const_mul K
  have hg0 : ∀ y, 0 ≤ g y := fun y => Set.indicator_nonneg
    (fun _ hy => mul_nonneg hK (Real.rpow_nonneg (ht2.le.trans (le_of_lt hy)) _)) y
  have hbound : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0:ℝ))),
      ‖majorKernel (t / y) * bandKernel H y / y‖ ≤ g y := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy : (0:ℝ) < y := hy
    by_cases hyt : y ∈ Set.Ioi (t / 2)
    · simp only [g, Set.indicator_of_mem hyt]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hy, div_le_iff₀ hy]
      have hrp : y ^ (-3 : ℝ) * y = (y ^ 2)⁻¹ := by
        rw [Real.rpow_neg hy.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        field_simp
      calc |majorKernel (t / y)| * |bandKernel H y| ≤ 6 * (t / y) ^ 2 * (H / Real.pi) :=
            mul_le_mul (majorKernel_abs_le _) (bandKernel_abs_le hH y) (abs_nonneg _) (by positivity)
        _ = K * y ^ (-3 : ℝ) * y := by
            rw [mul_assoc K, hrp]; simp only [K]; field_simp
    · have : 2 ≤ t / y := by
        simp only [Set.mem_Ioi, not_lt] at hyt
        rw [le_div_iff₀ hy]; linarith
      have hzero : majorKernel (t / y) = 0 := majorKernel_eq_zero this
      rw [hzero, zero_mul, zero_div, norm_zero]
      exact hg0 y
  have := norm_integral_le_of_norm_le hgint.integrableOn hbound
  rw [Real.norm_eq_abs] at this
  refine (this.trans (setIntegral_le_integral hgint (Filter.Eventually.of_forall hg0))).trans ?_
  rw [integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) ht2]
  have hone : (t / 2) ^ ((-3 : ℝ) + 1) = 4 / t ^ 2 := by
    rw [show (-3 : ℝ) + 1 = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg ht2.le, Real.rpow_natCast]
    field_simp; ring
  rw [hone]
  simp only [K]
  apply le_of_eq
  field_simp
  ring
