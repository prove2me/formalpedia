-- Prove2me | solution 2 for QuaternionicChiralZeno.thm18_k2_finite_window_h_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:14.659947+00:00
-- url     : https://prove2.me/submissions/badd8fdd-a5da-4296-a916-162c193f106f

import Mathlib
import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat
theorem solution :
    -- Numerator of (2*g+1)^3 - 4*(g-1)^2*(2*g+3)*(9/4) multiplied by 4^3 = 64 for g = gn/4:
    -- Let gn = 4*g, then 4*(gn+2)^3 - 9*(gn-4)^2*(gn+6) has same sign as det_Moore(k=0)!
    let f (gn : Int) : Int := 4 * (gn + 2) * (gn + 2) * (gn + 2) - 9 * (gn - 4) * (gn - 4) * (gn + 6)
    f 1 < 0 ∧ f 4 > 0 ∧ f 16 < 0 := by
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
