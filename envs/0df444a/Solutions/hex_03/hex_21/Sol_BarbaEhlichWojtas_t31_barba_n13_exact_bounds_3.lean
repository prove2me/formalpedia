-- Prove2me | solution 3 for BarbaEhlichWojtas.t31_barba_n13_exact_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.923221+00:00
-- url     : https://prove2.me/submissions/bfd2aee1-7fb8-4f66-b59a-c8a8c204cbdc

import Mathlib
import Definitions.hex_65.hex_e5.Def_BarbaEhlichWojtasOrthogonal_9T1S2J

open BarbaEhlichWojtas BarbaEhlichWojtas.PExpr
theorem solution :
    -- ||Q_13||_1 = 5 + 24 sqrt(3) < 13 sqrt(13)
    -- Square: 25 + 1728 + 240 sqrt(3) = 1753 + 240 sqrt(3) vs 2197 <=> 240 sqrt(3) < 444 <=> 57600*3 = 172800 < 197136 = 444^2
    (240 : Int) * 240 * 3 < 444 * 444 ∧ (2197 : Int) - 1753 = 444 ∧ (12 : Int) * 12 + 25 = 169 := by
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
