-- Prove2me | solution 1 for LL_CritZeroGrid1201.em64_error
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-03T00:44:37.984258+00:00
-- url     : https://prove2.me/submissions/834953a5-e510-4ee9-8901-61207df4a2d4

import Definitions.hex_9a.hex_46.Def_LL_CritZeroGrid1201_EMApprox
import Theorems.hex_ef.hex_ec.Thm_LL_EMHalf1201_LFunction_EM2_bound

open LL_CritZeroGrid1201

theorem solution (χ : DirichletCharacter ℂ 13) (s : ℂ)
    (hr : s.re = 1 / 2) (hi : |s.im| ≤ 7 / 8) :
    ‖DirichletCharacter.LFunction χ s - gridEM χ s‖ ≤ 1 / 1000 := by
  have hs : 0 < s.re := by rw [hr]; norm_num
  have h1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hr
  have H := LL_EMHalf1201.LFunction_EM2_bound χ hs h1 64
  change ‖DirichletCharacter.LFunction χ s - gridEM χ s‖ ≤ _ at H
  apply H.trans
  simp only [hr]
  have him : s.im ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 hi
  have hnS : ‖s‖ ≤ (11 / 10 : ℝ) := by
    have h := Complex.sq_norm s
    rw [Complex.normSq_apply, hr] at h
    nlinarith [norm_nonneg s]
  have hnS1 : ‖s + 1‖ ≤ (7 / 4 : ℝ) := by
    have h := Complex.sq_norm (s + 1)
    rw [Complex.normSq_apply] at h
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero, hr] at h
    nlinarith [norm_nonneg (s + 1)]
  have h13 : (13 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 3 := by
    have h := Real.rpow_le_rpow_of_nonpos (x := (9 : ℝ)) (y := 13)
      (z := -(1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 9), ← Real.sqrt_eq_rpow] at h
    norm_num at h ⊢
    exact h
  have h64 : (64 : ℝ) ^ (-(1 / 2 : ℝ) - 1) = 1 / 512 := by
    rw [show (-(1 / 2 : ℝ) - 1) = -(1 / 2 + 1) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 64), Real.rpow_add (by norm_num : (0 : ℝ) < 64),
      ← Real.sqrt_eq_rpow, Real.rpow_one]
    norm_num
  have hsum : (∑ a ∈ Finset.Icc (1 : ℕ) 13, ‖χ (a : ZMod 13)‖ *
      ((64 : ℝ) + (a : ℝ) / 13) ^ (-(1 / 2 : ℝ) - 1)) ≤ 13 / 512 := by
    calc
      _ ≤ ∑ _a ∈ Finset.Icc (1 : ℕ) 13, (1 / 512 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        have ha : (64 : ℝ) ≤ 64 + (a : ℝ) / 13 := le_add_of_nonneg_right (by positivity)
        have hb := Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ) - 1)
          (by norm_num : (0 : ℝ) < 64) ha (by norm_num)
        rw [h64] at hb
        calc
          _ ≤ 1 * (1 / 512 : ℝ) :=
            mul_le_mul (χ.norm_le_one (a : ZMod 13)) hb (by positivity) (by norm_num)
          _ = _ := by ring
      _ = _ := by norm_num [Nat.card_Icc]
  calc
    _ ≤ (11 / 10 : ℝ) * (7 / 4) / 12 * (1 / 3) * (13 / 512) / (1 / 2 + 1) := by
      gcongr <;> norm_num only [Nat.cast_ofNat] at * <;> assumption
    _ ≤ _ := by norm_num
