-- Prove2me | solution 2 for QuantumBirkhoffMSS.thm_n5_I1J4_convexity_failure_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:00.294777+00:00
-- url     : https://prove2.me/submissions/13190439-e9d7-4970-9d3f-33f67cf65ae8

import Mathlib
import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS
theorem solution :
    evalPolyInt [1, -50, 800, -4800, 9600, -3840] 25 < 0 ∧
    0 < evalPolyInt [1, -25, 200, -600, 600, -120] 13 ∧
    0 < evalPolyInt [5, -100, 600, -1200, 600] 13 ∧
    0 < evalPolyInt [20, -300, 1200, -1200] 13 ∧
    0 < evalPolyInt [60, -600, 1200] 13 ∧
    0 < evalPolyInt [120, -600] 13 ∧
    evalPolyInt [200, -1440, 2052, -456] 5 < 0 ∧
    evalPolyInt [200, -3600, 12825, -7125] 13 < 0 ∧
    0 < 1200 * 5 - 1440 * 2 := by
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
