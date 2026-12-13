-- Prove2me | solution 2 for QuaternionicChiralZeno.thm12_chiral_magic_ray_and_diode_sign_flip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:10.526349+00:00
-- url     : https://prove2.me/submissions/78009d4c-ce61-4542-a536-ff27aa3827e1

import Mathlib
import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat
theorem solution :
    let gx : Int := 9 * 120; let gy : Int := 4 * 120; let gz : Int := 1 * 120
    let hx : Int := 80 * 12; let hy : Int := 45 * 12; let hz : Int := 144 * 12
    ((4 - 1 : Int) * (4 - 1) * 80 * 80 / (4 * 1) = 120 * 120) ∧
    ((1 - 9 : Int) * (1 - 9) * 45 * 45 / (1 * 9) = 120 * 120) ∧
    ((9 - 4 : Int) * (9 - 4) * 144 * 144 / (9 * 4) = 120 * 120) ∧
    pauliMooreDet gx gy gz hx hy hz 0 > 0 ∧
    pauliMooreDet gx gy gz (-hx) (-hy) (-hz) 0 < 0 := by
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
