-- Prove2me | solution 1 for MobiusLadderKPowerCore.poly_det_Q
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:27:04.518069+00:00
-- url     : https://prove2.me/submissions/e70127f9-ed7e-42fb-be42-ce254230d791

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (h p : Int) :
    p * (-6 * (2 * h + 3 * p) + p) + (2 * h + 3 * p) * (2 * h + 3 * p)
    = 4 * (h * h - 2 * p * p) := by
  have c1 : p * (-6 * (2 * h + 3 * p)) = -12 * (h * p) - 18 * (p * p) := by
    have t1 : -6 * (2 * h + 3 * p) = -(12 * h + 18 * p) := by omega
    rw [t1, Int.mul_neg, Int.mul_add]
    have t2 : p * (12 * h) = 12 * (h * p) := by rw [Int.mul_left_comm, Int.mul_comm p h]
    have t3 : p * (18 * p) = 18 * (p * p) := Int.mul_left_comm p 18 p
    rw [t2, t3]
    omega
  have c2 : (2 * h) * (2 * h) = 4 * (h * h) := by
    rw [Int.mul_assoc, Int.mul_left_comm h 2 h, ← Int.mul_assoc]; rfl
  have c3 : (2 * h) * (3 * p) = 6 * (h * p) := by
    rw [Int.mul_assoc, Int.mul_left_comm h 3 p, ← Int.mul_assoc]; rfl
  have c4 : (3 * p) * (2 * h) = 6 * (h * p) := by
    rw [Int.mul_assoc, Int.mul_left_comm p 2 h, ← Int.mul_assoc, Int.mul_comm p h]; rfl
  have c5 : (3 * p) * (3 * p) = 9 * (p * p) := by
    rw [Int.mul_assoc, Int.mul_left_comm p 3 p, ← Int.mul_assoc]; rfl
  have c6 : 2 * p * p = 2 * (p * p) := Int.mul_assoc _ _ _
  rw [Int.mul_add, c1, c6]
  simp only [Int.add_mul, Int.mul_add, c2, c3, c4, c5]
  omega
