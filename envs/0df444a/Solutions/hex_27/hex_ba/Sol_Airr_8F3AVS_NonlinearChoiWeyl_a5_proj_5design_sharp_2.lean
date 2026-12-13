-- Prove2me | solution 2 for Airr_8F3AVS.NonlinearChoiWeyl.a5_proj_5design_sharp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:48.337232+00:00
-- url     : https://prove2.me/submissions/cbd7f2fc-b056-4fe7-8ef4-ec322dc522ca

import Mathlib
import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt
theorem solution :
    a5CharSum 0 = ZPhi.ofInt 60 ∧
    a5CharSum 1 = ZPhi.ofInt 0 ∧
    a5CharSum 2 = ZPhi.ofInt 0 ∧
    a5CharSum 3 = ZPhi.ofInt 0 ∧
    a5CharSum 4 = ZPhi.ofInt 0 ∧
    a5CharSum 5 = ZPhi.ofInt 0 ∧
    a5CharSum 6 = ZPhi.ofInt 60 := by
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
