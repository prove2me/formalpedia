-- Prove2me | solution 3 for PionEmFormFactorCerts.thm_row_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:36.601833+00:00
-- url     : https://prove2.me/submissions/8d61e9c7-eede-420a-894a-7a9311bf0882

import Mathlib
import Definitions.hex_68.hex_5b.Def_PionEmFormFactorCerts_805BHS

open PionEmFormFactorCerts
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
