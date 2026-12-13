-- Prove2me | solution 2 for Airr_994VCY.OV100.five_vec_sharp_rfock_7_4_end_to_end
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:30.282348+00:00
-- url     : https://prove2.me/submissions/f41d2fec-61e6-47a2-96a4-d4a223915e2d

import Mathlib
import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt
theorem solution (N D : Int) (hq : D ≤ 6 * N) :
    let P := 285 * D + 18 * N
    let S := 935 * D + 6 * N
    4 * (5 * P - S) - 7 * P = 35 * (6 * N - D) ∧
    7 * P ≤ 4 * (5 * P - S) ∧
    (4 * (5 * P - S) = 7 * P ↔ 6 * N = D) := by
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
