-- Prove2me | solution 3 for ExteriorOperatorJensen.d3_block_blowup_m2_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:19:27.637374+00:00
-- url     : https://prove2.me/submissions/6b54bb13-8024-4f50-86fe-58a3dc71baf8

import Mathlib
import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution : 81 * 8 > 9 * 64 ∧ 81 * 3 < 4 * 64 := by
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
