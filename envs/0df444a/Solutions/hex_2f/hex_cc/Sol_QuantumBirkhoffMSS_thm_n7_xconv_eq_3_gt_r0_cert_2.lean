-- Prove2me | solution 2 for QuantumBirkhoffMSS.thm_n7_xconv_eq_3_gt_r0_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:14.169883+00:00
-- url     : https://prove2.me/submissions/a100c24f-36b8-4a33-b029-965f9547aa7f

import Mathlib
import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS
theorem solution :
    (7 * 3 * 3 - 4 * (7 - 2) * 3 - (7 - 4) = 0) ∧
    0 < evalPolyInt [1, -49, 882, -7350, 29400, -52920, 35280, -5040] 21 ∧
    0 < evalPolyInt [7, -294, 4410, -29400, 88200, -105840, 35280] 21 ∧
    0 < evalPolyInt [42, -1470, 17640, -88200, 176400, -105840] 21 ∧
    0 < evalPolyInt [210, -5880, 52920, -176400, 176400] 21 ∧
    0 < evalPolyInt [840, -17640, 105840, -176400] 21 ∧
    0 < evalPolyInt [2520, -35280, 105840] 21 ∧
    0 < evalPolyInt [5040, -35280] 21 := by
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
