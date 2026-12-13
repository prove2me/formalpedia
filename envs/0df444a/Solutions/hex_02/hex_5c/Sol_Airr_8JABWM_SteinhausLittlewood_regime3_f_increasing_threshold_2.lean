-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.regime3_f_increasing_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:27.733347+00:00
-- url     : https://prove2.me/submissions/2cfcceb3-4295-4a27-9ab6-152c3ad29f64

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt
theorem solution :
    let a : Int := 196349
    let S : Int := 1000000
    let y2 : Int := 8246 * 8246
    let Y : Int := 100000000
    (4 * a * S * y2 * Y + 3 * a * a * Y * Y) < (4 * S * S - 4 * a * S + a * a) * y2 * y2 := by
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
