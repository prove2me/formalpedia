-- Prove2me | solution 1 for Helfgott.nonprime_lt_large_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T13:39:53.950739+00:00
-- url     : https://prove2.me/submissions/fc8e4efe-5a1e-41da-9d09-dad05b3f3498

import Mathlib
import Theorems.hex_22.hex_51.Thm_TaoFivePrimes_rosser_schoenfeld_psi_le

open Finset
open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 1000000

namespace Helfgott

/-- For `y ≥ 10^12` one has `y^{1/3} ≤ √y / 100`. -/
private lemma rpow_third_le_sqrt (y : ℝ) (hy : (10 : ℝ) ^ 12 ≤ y) :
    y ^ ((3 : ℝ)⁻¹) ≤ Real.sqrt y / 100 := by
  have hy0 : (0 : ℝ) < y := by linarith
  have h1 : (0 : ℝ) ≤ y ^ ((3 : ℝ)⁻¹) := Real.rpow_nonneg hy0.le _
  have h2 : (0 : ℝ) ≤ Real.sqrt y / 100 := by positivity
  refine (Real.rpow_le_rpow_iff h1 h2 (by norm_num : (0 : ℝ) < 6)).mp ?_
  have hL : (y ^ ((3 : ℝ)⁻¹)) ^ (6 : ℝ) = y ^ 2 := by
    rw [← Real.rpow_mul hy0.le]
    have h : y ^ ((3 : ℝ)⁻¹ * 6) = y ^ (2 : ℝ) := by norm_num
    rw [h]
    simp
  have hs : (Real.sqrt y) ^ (6 : ℝ) = y ^ 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.rpow_mul (Real.sqrt_nonneg y), Real.rpow_two,
      Real.sq_sqrt hy0.le]
    exact Real.rpow_natCast y 3
  have h100 : (100 : ℝ) ^ (6 : ℝ) = 10 ^ 12 := by
    simp
    norm_num
  have hR : (Real.sqrt y / 100) ^ (6 : ℝ) = y ^ 3 / 10 ^ 12 := by
    rw [Real.div_rpow (Real.sqrt_nonneg y) (by norm_num : (0 : ℝ) ≤ 100), hs, h100]
  rw [hL, hR, le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 12)]
  calc y ^ 2 * 10 ^ 12 ≤ y ^ 2 * y := mul_le_mul_of_nonneg_left hy (sq_nonneg y)
    _ = y ^ 3 := by ring

theorem nonprime_lt_large_book (y : ℝ) (hy : 10 ^ 12 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) <
      1.4262 * Real.sqrt y := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hIoc : Finset.Ioc (0 : ℕ) ⌊y⌋₊ = Finset.Icc 1 ⌊y⌋₊ := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hEq : (∑ n ∈ Icc 1 ⌊y⌋₊,
        (if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)))
      = Chebyshev.psi y - Chebyshev.theta y := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, hIoc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : n.Prime <;> simp [h]
  rw [hEq]
  have hb := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y
  have h₁ := TaoFivePrimes.rosser_schoenfeld_psi_le (y ^ ((2 : ℝ)⁻¹))
    (Real.rpow_pos_of_pos hy0 _)
  have h₂ := TaoFivePrimes.rosser_schoenfeld_psi_le (y ^ ((3 : ℝ)⁻¹))
    (Real.rpow_pos_of_pos hy0 _)
  have h₃ := TaoFivePrimes.rosser_schoenfeld_psi_le (y ^ ((5 : ℝ)⁻¹))
    (Real.rpow_pos_of_pos hy0 _)
  have h35 : y ^ ((5 : ℝ)⁻¹) ≤ y ^ ((3 : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsq : Real.sqrt y = y ^ ((2 : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hkey : y ^ ((3 : ℝ)⁻¹) ≤ Real.sqrt y / 100 := rpow_third_le_sqrt y hy
  have hs : (0 : ℝ) < Real.sqrt y := Real.sqrt_pos.2 hy0
  nlinarith [hb, h₁, h₂, h₃, h35, hsq, hkey, hs]

end Helfgott

theorem solution (y : ℝ) (hy : 10 ^ 12 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (if n.Prime then 0 else (ArithmeticFunction.vonMangoldt n : ℝ)) <
      1.4262 * Real.sqrt y :=
  Helfgott.nonprime_lt_large_book y hy
