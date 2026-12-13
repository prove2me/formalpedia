-- Prove2me | solution 2 for F128ChebyshevPrismCoronaCore.cycle_prism_r3_D3_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:51.672135+00:00
-- url     : https://prove2.me/submissions/7e59a48b-8a1b-45b6-bfe1-38cbd190d8c9

import Mathlib
import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore
theorem solution :
    let d := (3 : Int)
    let y := -d
    let b00 := d - chebS y 0
    let b01 := chebS y 1 + 1
    let b11 := -chebS y 2
    b00 * b11 - b01 * b01 = -20 := by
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
