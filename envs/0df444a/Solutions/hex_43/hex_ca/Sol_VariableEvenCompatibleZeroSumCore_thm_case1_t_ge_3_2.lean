-- Prove2me | solution 2 for VariableEvenCompatibleZeroSumCore.thm_case1_t_ge_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:34.563347+00:00
-- url     : https://prove2.me/submissions/b0bce54d-1a2b-4a1a-b4cc-41896867382b

import Mathlib
import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore
theorem solution (n r1 r2 : Nat)
    (hr1 : r1 ≤ n - 2) (hr2 : r2 ≤ n - 2) (hsum : r1 + r2 = 2 * n) (hn : 6 ≤ n) :
    False := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
