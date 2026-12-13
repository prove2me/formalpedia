-- Prove2me | solution 2 for PolyakovChiralCerts.ym100_full_24row_suite_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:48.791476+00:00
-- url     : https://prove2.me/submissions/28e329fb-5687-4967-86cd-ce4654ee9ffd

import Mathlib
import Definitions.hex_c7.hex_18.Def_PolyakovChiralCerts_8SNAEV

open PolyakovChiralCerts
theorem solution :
    (shiftedPositivityOk && checkT1 table1 && checkT2 table2 && checkT3 table3) = true := by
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
