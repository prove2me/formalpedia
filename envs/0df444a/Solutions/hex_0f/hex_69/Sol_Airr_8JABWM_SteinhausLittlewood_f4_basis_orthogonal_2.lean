-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.f4_basis_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:12.132483+00:00
-- url     : https://prove2.me/submissions/65d92c49-06f3-484c-8cc8-a2a23a67f7ce

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt
theorem solution :
    let v1 := [1, 1, 1, -1]
    let v2 := [1, -1, 1, 1]
    let v3 := [1, 1, -1, 1]
    let v4 := [1, -1, -1, -1]
    (dot4 v1 v1 = 4 ∧ dot4 v2 v2 = 4 ∧ dot4 v3 v3 = 4 ∧ dot4 v4 v4 = 4) ∧
    (dot4 v1 v2 = 0 ∧ dot4 v1 v3 = 0 ∧ dot4 v1 v4 = 0 ∧
     dot4 v2 v3 = 0 ∧ dot4 v2 v4 = 0 ∧ dot4 v3 v4 = 0) := by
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
