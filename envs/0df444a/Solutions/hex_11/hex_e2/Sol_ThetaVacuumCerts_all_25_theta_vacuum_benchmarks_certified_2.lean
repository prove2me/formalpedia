-- Prove2me | solution 2 for ThetaVacuumCerts.all_25_theta_vacuum_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:03.627421+00:00
-- url     : https://prove2.me/submissions/9e19aa5e-4148-49ed-bd75-90bba26d102f

import Mathlib
import Definitions.hex_99.hex_bd.Def_ThetaVacuumCerts_8CEVAH

open ThetaVacuumCerts
theorem solution :
    check_topological_combinatorics = true /\
    check_table1_2d_theta = true /\
    check_table2_4d_be = true /\
    check_table3_4d_adm = true := by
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
