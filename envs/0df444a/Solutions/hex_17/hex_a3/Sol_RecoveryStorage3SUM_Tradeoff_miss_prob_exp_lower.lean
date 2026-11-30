-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.miss_prob_exp_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:07:20.525132+00:00
-- url     : https://prove2.me/submissions/e4aafe6d-5b4f-4aa4-af47-03c847c7fbad

import Theorems.hex_75.hex_87.Thm_RecoveryStorage3SUM_Tradeoff_miss_prob_lower

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution (a b m : ℕ) (hb : b ≤ a) (hm : m ≤ b) :
    Real.exp (-((m : ℝ) * ((a : ℝ) - b) / ((b : ℝ) - m + 1))) ≤
      (b.choose m : ℝ) / (a.choose m : ℝ) := by
  have hlow := miss_prob_lower a b m hb hm
  have hbm : (m : ℝ) ≤ b := by exact_mod_cast hm
  have hab : (b : ℝ) ≤ a := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < (b : ℝ) - m + 1 := by linarith
  have ha1 : (0 : ℝ) < (a : ℝ) - m + 1 := by linarith
  set y : ℝ := ((b : ℝ) - m + 1) / ((a : ℝ) - m + 1) with hy
  have hypos : 0 < y := div_pos hb1 ha1
  have hlog : 1 - y⁻¹ ≤ Real.log y := Real.one_sub_inv_le_log_of_pos hypos
  have heq : -((m : ℝ) * ((a : ℝ) - b) / ((b : ℝ) - m + 1)) = (m : ℝ) * (1 - y⁻¹) := by
    rw [hy, inv_div]; field_simp; ring
  rw [heq]
  calc Real.exp ((m : ℝ) * (1 - y⁻¹)) ≤ Real.exp ((m : ℝ) * Real.log y) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)
    _ = y ^ m := by rw [Real.exp_nat_mul, Real.exp_log hypos]
    _ ≤ _ := hlow
