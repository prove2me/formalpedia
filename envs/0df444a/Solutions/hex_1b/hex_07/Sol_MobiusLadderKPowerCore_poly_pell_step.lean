-- Prove2me | solution 1 for MobiusLadderKPowerCore.poly_pell_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:24:38.217561+00:00
-- url     : https://prove2.me/submissions/a7d1c262-468b-48e9-859d-dbcca6cfc809

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (h p : Int) :
    (h + 2 * p) * (h + 2 * p) - 2 * (h + p) * (h + p) = -(h * h - 2 * p * p) := by
  have c1 : h * (2 * p) = 2 * (h * p) := by rw [← Int.mul_assoc, Int.mul_comm h 2, Int.mul_assoc]
  have c2 : (2 * p) * h = 2 * (h * p) := by rw [Int.mul_assoc, Int.mul_comm p h]
  have c3 : (2 * p) * (2 * p) = 4 * (p * p) := by
    rw [Int.mul_assoc, Int.mul_left_comm p 2 p, ← Int.mul_assoc]; rfl
  have c4 : p * h = h * p := Int.mul_comm p h
  have c5 : 2 * (h + p) * (h + p) = 2 * ((h + p) * (h + p)) := Int.mul_assoc _ _ _
  have c6 : 2 * p * p = 2 * (p * p) := Int.mul_assoc _ _ _
  rw [c5, c6]
  simp only [Int.add_mul, Int.mul_add, c1, c2, c3, c4]
  omega
