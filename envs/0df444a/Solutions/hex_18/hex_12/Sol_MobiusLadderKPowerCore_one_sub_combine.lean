-- Prove2me | solution 1 for MobiusLadderKPowerCore.one_sub_combine
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:26:13.927834+00:00
-- url     : https://prove2.me/submissions/d70a9458-e2ee-4fd6-a86e-7295972dba0d

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH
import Theorems.hex_cb.hex_f4.Thm_MobiusLadderKPowerCore_poly_one_sub

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (s h p : Int) (hPell : h * h - 2 * p * p = s) (hSq : s * s = 1) :
    1 - s * (h + 2 * p) * (h + p) = -s * (3 * h + 4 * p) * p := by
  have hMul : s * ((h + 2 * p) * (h + p)) - s * ((3 * h + 4 * p) * p) = 1 := by
    rw [← Int.mul_sub, poly_one_sub h p, hPell, hSq]
  have a1 : s * (h + 2 * p) * (h + p) = s * ((h + 2 * p) * (h + p)) := Int.mul_assoc _ _ _
  have a2 : -s * (3 * h + 4 * p) * p = -(s * ((3 * h + 4 * p) * p)) := by
    rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
  rw [a1, a2]
  omega
