-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.miss_prob_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:01:57.072306+00:00
-- url     : https://prove2.me/submissions/7ed1319c-f1d6-431f-9361-7438a4295c9e

import Theorems.hex_75.hex_87.Thm_RecoveryStorage3SUM_Tradeoff_miss_prob_lower

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution (a b m : ℕ) (hb : b ≤ a) (hm : m ≤ b) :
    1 - (m : ℝ) * ((a : ℝ) - b) / ((a : ℝ) - m + 1) ≤ (b.choose m : ℝ) / (a.choose m : ℝ) := by
  have hlow := miss_prob_lower a b m hb hm
  have hbm : (m : ℝ) ≤ b := by exact_mod_cast hm
  have hab : (b : ℝ) ≤ a := by exact_mod_cast hb
  have ha1 : (0 : ℝ) < (a : ℝ) - m + 1 := by linarith
  set x : ℝ := -(((a : ℝ) - b) / ((a : ℝ) - m + 1)) with hx
  have hx1 : -1 ≤ x := by
    rw [hx, neg_le_neg_iff, div_le_one ha1]; linarith
  have hb' := one_add_mul_le_pow (show (-2 : ℝ) ≤ x by linarith) m
  have heq : 1 + x = ((b : ℝ) - m + 1) / ((a : ℝ) - m + 1) := by
    rw [hx]; field_simp; ring
  rw [heq] at hb'
  have : 1 - (m : ℝ) * ((a : ℝ) - b) / ((a : ℝ) - m + 1) = 1 + (m : ℝ) * x := by
    rw [hx]; ring
  rw [this]; linarith
