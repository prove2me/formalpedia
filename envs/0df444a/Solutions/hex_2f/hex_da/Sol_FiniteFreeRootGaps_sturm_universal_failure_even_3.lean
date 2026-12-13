-- Prove2me | solution 3 for FiniteFreeRootGaps.sturm_universal_failure_even
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:40:14.976786+00:00
-- url     : https://prove2.me/submissions/0597ec4b-16a4-467e-9a20-e002c61c7567

import Mathlib
import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps
theorem solution (d : Nat) (hd : 4 ≤ d) :
    80000 * (2 * d + 1) < 98596 * (2 * d) := by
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
