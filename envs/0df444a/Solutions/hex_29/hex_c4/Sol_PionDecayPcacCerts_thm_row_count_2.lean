-- Prove2me | solution 2 for PionDecayPcacCerts.thm_row_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:36.561673+00:00
-- url     : https://prove2.me/submissions/7fba3916-95ad-4389-8a51-8847b67667d5

import Mathlib
import Definitions.hex_f2.hex_ea.Def_PionDecayPcacCerts_9SMRRS

open PionDecayPcacCerts
theorem solution : ieq (table1.length + table2.length + table3.length) 22 = true := by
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
