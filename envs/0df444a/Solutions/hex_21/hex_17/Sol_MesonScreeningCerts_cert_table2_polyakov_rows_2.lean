-- Prove2me | solution 2 for MesonScreeningCerts.cert_table2_polyakov_rows
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:22.726137+00:00
-- url     : https://prove2.me/submissions/99d5bd75-7f34-440d-a626-c0340793757c

import Mathlib
import Definitions.hex_ee.hex_14.Def_MesonScreeningCerts_8ZF8V2

open MesonScreeningCerts
theorem solution :
    table2.all checkT2Row = true := by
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
