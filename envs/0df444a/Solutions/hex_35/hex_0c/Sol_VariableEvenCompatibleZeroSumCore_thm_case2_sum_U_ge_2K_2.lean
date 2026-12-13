-- Prove2me | solution 2 for VariableEvenCompatibleZeroSumCore.thm_case2_sum_U_ge_2K
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:00.829612+00:00
-- url     : https://prove2.me/submissions/bdc62731-2984-4e80-911b-597dc5f1f27f

import Mathlib
import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore
theorem solution (K M n r1 O_all O_rest : Nat)
    (hM : 2 * K ≤ M) (hn : 4 * K + 2 * M = n)
    (hr1 : r1 ≤ n) (hO_all : 6 * O_all ≤ 2 * n) (hO_all_even : O_all % 2 = 0)
    (hO_rest : 6 * O_rest ≤ 2 * n - r1) :
    2 * K ≤ (2 * n - 2 * O_all) / 4 ∧ K ≤ (2 * n - r1 - 2 * O_rest) / 4 := by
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
