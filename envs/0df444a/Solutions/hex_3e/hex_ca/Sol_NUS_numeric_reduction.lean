-- Prove2me | solution 1 for NUS.numeric_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:23.689597+00:00
-- url     : https://prove2.me/submissions/aeabbd4a-48e7-482f-b598-98770d80616c

import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Definitions.hex_fd.hex_26.Def_NUSLean_Main

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ p n : ℕ, 64 ≤ p → 2 ≤ n →
      Real.log p ≤ C * (Real.sqrt n + n / Real.log p) * Real.log n →
      c * (Real.log p / Real.log (Real.log p)) ^ 2 ≤ n := by
  refine ⟨min 1 (1 / (16 * C ^ 2)), by positivity, ?_⟩
  intro p n hp hn hkey
  set X := Real.log p with hXdef
  set L := Real.log X with hLdef
  -- basic estimates
  have hX4 : 4 ≤ X := by
    have h1 : Real.log 64 ≤ X := by
      apply Real.log_le_log (by norm_num)
      exact_mod_cast hp
    have h2 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      norm_num
    have h3 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ L := by
    have h1 : Real.log 4 ≤ L := by
      apply Real.log_le_log (by norm_num) hX4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h3 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt hn
  have hsn1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hsn0 : 0 < Real.sqrt n := by linarith
  have hlogn0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rcases le_or_gt (X ^ 2) (n : ℝ) with hcase | hcase
  · -- if `n ≥ X²` the bound is immediate
    have hXL : X / L ≤ X := by
      rw [div_le_iff₀ hL0]
      nlinarith
    have h1 : (X / L) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hXL 2
    calc min 1 (1 / (16 * C ^ 2)) * (X / L) ^ 2
        ≤ 1 * (X / L) ^ 2 := by
          apply mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = (X / L) ^ 2 := one_mul _
      _ ≤ X ^ 2 := h1
      _ ≤ n := hcase
  · -- otherwise `n < X²`; then `√n ≤ X`, `n/X ≤ √n`, `log n ≤ 2 log X`
    have hsX : Real.sqrt n ≤ X := by
      have := Real.sqrt_le_sqrt hcase.le
      rwa [Real.sqrt_sq hX0.le] at this
    have hnX : (n : ℝ) / X ≤ Real.sqrt n := by
      rw [div_le_iff₀ hX0]
      calc (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn0.le).symm
        _ ≤ Real.sqrt n * X := by
            apply mul_le_mul_of_nonneg_left hsX hsn0.le
    have hlogn : Real.log n ≤ 2 * L := by
      calc Real.log n ≤ Real.log (X ^ 2) := Real.log_le_log hn0 hcase.le
        _ = 2 * L := by rw [Real.log_pow, hLdef]; norm_num
    -- hence `X ≤ 4C√n·L`
    have hXb : X ≤ 4 * C * Real.sqrt n * L := by
      have hstep : C * (Real.sqrt n + n / X) * Real.log n ≤
          C * (Real.sqrt n + Real.sqrt n) * (2 * L) := by
        gcongr
      calc X ≤ C * (Real.sqrt n + n / X) * Real.log n := hkey
        _ ≤ C * (Real.sqrt n + Real.sqrt n) * (2 * L) := hstep
        _ = 4 * C * Real.sqrt n * L := by ring
    -- square it
    have hXsq : X ^ 2 ≤ 16 * C ^ 2 * n * L ^ 2 := by
      have h := pow_le_pow_left₀ hX0.le hXb 2
      calc X ^ 2 ≤ (4 * C * Real.sqrt n * L) ^ 2 := h
        _ = 16 * C ^ 2 * (Real.sqrt n * Real.sqrt n) * L ^ 2 := by ring
        _ = 16 * C ^ 2 * n * L ^ 2 := by rw [Real.mul_self_sqrt hn0.le]
    have hdiv : (X / L) ^ 2 ≤ 16 * C ^ 2 * n := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      linarith
    calc min 1 (1 / (16 * C ^ 2)) * (X / L) ^ 2
        ≤ 1 / (16 * C ^ 2) * (X / L) ^ 2 := by
          apply mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ 1 / (16 * C ^ 2) * (16 * C ^ 2 * n) := by
          apply mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = n := by field_simp
end NUS
