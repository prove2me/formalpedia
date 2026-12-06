-- Prove2me | solution 1 for ssc_d1_cost_absorption
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:00.931578+00:00
-- url     : https://prove2.me/submissions/e64b8435-6005-41b8-82e5-0488d7b7a2a4

import Definitions.hex_69.hex_63.Def_SscTensor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


theorem solution (s : ℕ) (hs : 2 ≤ s) :
    (s:ℝ)^(9/10:ℝ) ≤ 4*Ssc.cspExponent s ∧
    (Real.logb 2 (s:ℝ))^2 ≤ 1000*Ssc.cspExponent s := by
  let x := (s:ℝ)
  let L := Real.logb 2 x
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hs
  have positive : 0 < x := by linarith
  have h1 : 1 ≤ L := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx
  have denom : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have fifth : L ≤ 10*x^(1/5:ℝ) := by
    change Real.log x / Real.log 2 ≤ _
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    have logbound := Real.log_le_rpow_div positive.le (by norm_num : (0:ℝ) < 1/5)
    nlinarith [mul_nonneg (Real.rpow_nonneg positive.le (1/5:ℝ))
      (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  have twice : (x^(1/10:ℝ))^2 = x^(1/5:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul positive.le]; norm_num
  have rootBound : Real.sqrt L ≤ 4*x^(1/10:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow, twice]
    nlinarith [Real.rpow_nonneg positive.le (1/5:ℝ)]
  have linear : x^(9/10:ℝ)*x^(1/10:ℝ) = x := by
    rw [← Real.rpow_add positive]
    norm_num
  constructor
  · change x^(9/10:ℝ) ≤ 4*(x/Real.sqrt L)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ denom).mpr
    calc
      _ ≤ x^(9/10:ℝ)*(4*x^(1/10:ℝ)) := mul_le_mul_of_nonneg_left rootBound (by positivity)
      _ = 4*(x^(9/10:ℝ)*x^(1/10:ℝ)) := by ring
      _ = 4*x := by rw [linear]
  · change L^2 ≤ 1000*(x/Real.sqrt L)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ denom).mpr
    have sqrtSmall : Real.sqrt L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (L-1)]⟩
    have cubic : L^3 ≤ (10*x^(1/5:ℝ))^3 := pow_le_pow_left₀ (by linarith) fifth 3
    have cube : (x^(1/5:ℝ))^3 = x^(3/5:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul positive.le]; norm_num
    have low : x^(3/5:ℝ) ≤ x := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by norm_num : (3/5:ℝ) ≤ 1))
    rw [mul_pow, cube] at cubic
    nlinarith [mul_le_mul_of_nonneg_left sqrtSmall (sq_nonneg L)]
