-- Prove2me | solution 3 for CondExpCurvatureJump.popa_cross_curvature_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:18.569756+00:00
-- url     : https://prove2.me/submissions/35cc30b2-8a21-447f-9395-7251864af768

import Mathlib
import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump
theorem solution :
    -- On X1^2 in N1: E0=E2, E1=id -> (E0 - E2 + E1 - id) = 0
    (1 - 1 + 1 - 1 = (0 : Int)) ∧
    -- On X2^2 in N2: E0=E1, E2=id -> (E0 - E1 + E2 - id) = 0
    (1 - 1 + 1 - 1 = (0 : Int)) ∧
    -- On X1*Xp: E1=0, E0=0 -> (-E2 - id) + (+E2 + id) = 0
    ((-1 + 1 : Int) = 0) ∧
    -- On Xp^2: (E0 - E2 + E1 - id) + (E0 - E1 + E2 - id) + 2*(E1 + id) + 2*(E2 + id)
    --        = 2*E0 + 2*E1 + 2*E2 + 2*id
    ((1 + 1 : Int) = 2 ∧ (1 - 1 + 2 : Int) = 2 ∧ (-1 + 1 + 2 : Int) = 2 ∧ (-1 - 1 + 2 + 2 : Int) = 2) := by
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
