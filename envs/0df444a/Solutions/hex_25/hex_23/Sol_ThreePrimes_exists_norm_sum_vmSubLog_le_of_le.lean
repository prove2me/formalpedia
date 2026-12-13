-- Prove2me | solution 1 for ThreePrimes.exists_norm_sum_vmSubLog_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:30:54.779652+00:00
-- url     : https://prove2.me/submissions/ae708eae-c4c8-42a5-89c0-9fbce71c6f40

import Mathlib
import Definitions.hex_80.hex_d5.Def_TP_ThreePrimes_PNT
import Theorems.hex_af.hex_d4.Thm_ThreePrimes_exists_norm_sum_vmSubLog_le

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam
theorem solution (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ y : ℝ, Real.exp 1 ≤ y → ∀ m : ℕ, (m : ℝ) ≤ y →
      ‖∑ n ∈ Ioc 0 m, vmSubLog k n‖ ≤ C * y * (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) := by
  obtain ⟨C, hC, y₁, h⟩ := exists_norm_sum_vmSubLog_le k
  set S₁ : ℝ := ∑ n ∈ Ioc 0 ⌈y₁⌉₊, ‖vmSubLog k n‖ with hS₁
  have hS₁0 : 0 ≤ S₁ := sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨C + S₁ + 1, by positivity, fun y hy m hm ↦ ?_⟩
  have hy1 : 1 ≤ y := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hL1 : 1 ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 1) hy
    rwa [Real.log_exp] at this
  set Θ : ℝ := (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) with hΘ
  have hΘ1 : 1 ≤ Θ := one_le_pow₀ (Real.one_le_rpow hL1 (by norm_num))
  have hyΘ : 1 ≤ y * Θ := one_le_mul_of_one_le_of_one_le hy1 hΘ1
  rcases le_or_gt (m : ℝ) y₁ with hmy | hmy
  · have hmc : m ≤ ⌈y₁⌉₊ := by exact_mod_cast hmy.trans (Nat.le_ceil y₁)
    have h1 : ‖∑ n ∈ Ioc 0 m, vmSubLog k n‖ ≤ S₁ :=
      (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hmc)
        (fun _ _ _ ↦ norm_nonneg _))
    have : (C + S₁ + 1) * y * Θ = (C + S₁ + 1) * (y * Θ) := by ring
    rw [this]; nlinarith
  · rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0; simp only [Ioc_self, sum_empty, norm_zero]
      have : 0 ≤ y * Θ := by linarith
      have : (C + S₁ + 1) * y * Θ = (C + S₁ + 1) * (y * Θ) := by ring
      rw [this]; positivity
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have h1 := h m hmy.le
    rw [Nat.floor_natCast] at h1
    have hlm : Real.log m ≤ Real.log y := Real.log_le_log (by linarith) hm
    have hlm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    have h2 : (Real.log m ^ (15 / 16 : ℝ)) ^ (k + 1) ≤ Θ :=
      pow_le_pow_left₀ (Real.rpow_nonneg hlm0 _) (Real.rpow_le_rpow hlm0 hlm (by norm_num)) _
    have h3 : 0 ≤ (Real.log m ^ (15 / 16 : ℝ)) ^ (k + 1) := by positivity
    calc _ ≤ C * m * (Real.log m ^ (15 / 16 : ℝ)) ^ (k + 1) := h1
      _ ≤ C * y * Θ := mul_le_mul (mul_le_mul_of_nonneg_left hm hC.le) h2 h3 (by positivity)
      _ ≤ (C + S₁ + 1) * y * Θ := by
          have : 0 ≤ y * Θ := by linarith
          nlinarith
