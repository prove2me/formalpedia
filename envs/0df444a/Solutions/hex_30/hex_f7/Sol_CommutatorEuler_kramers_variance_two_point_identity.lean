-- Prove2me | solution 1 for CommutatorEuler.kramers_variance_two_point_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:17:57.72443+00:00
-- url     : https://prove2.me/submissions/a7e2f060-dc5d-44f9-8059-50a8b841ade4

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (w1 w2 x1 x2 : Int) :
    (w1 * x1 + w2 * x2) * (w1 * x1 + w2 * x2) -
    (w1 + w2) * (w1 * (x1 * x1) + w2 * (x2 * x2)) =
    -(w1 * w2 * ((x1 - x2) * (x1 - x2))) := by
  have lhs_exp :
      (w1 * x1 + w2 * x2) * (w1 * x1 + w2 * x2) =
      w1 * w1 * (x1 * x1) + 2 * (w1 * w2 * (x1 * x2)) + w2 * w2 * (x2 * x2) := by
    simp only [Int.add_mul, Int.mul_add]
    have t1 : w1 * x1 * (w1 * x1) = w1 * w1 * (x1 * x1) := by ac_rfl
    have t2 : w1 * x1 * (w2 * x2) = w1 * w2 * (x1 * x2) := by ac_rfl
    have t3 : w2 * x2 * (w1 * x1) = w1 * w2 * (x1 * x2) := by ac_rfl
    have t4 : w2 * x2 * (w2 * x2) = w2 * w2 * (x2 * x2) := by ac_rfl
    rw [t1, t2, t3, t4]
    omega
  have rhs_exp :
      (w1 + w2) * (w1 * (x1 * x1) + w2 * (x2 * x2)) =
      w1 * w1 * (x1 * x1) + w1 * w2 * (x2 * x2) + w1 * w2 * (x1 * x1) + w2 * w2 * (x2 * x2) := by
    simp only [Int.add_mul, Int.mul_add]
    have t1 : w1 * (w1 * (x1 * x1)) = w1 * w1 * (x1 * x1) := by ac_rfl
    have t2 : w1 * (w2 * (x2 * x2)) = w1 * w2 * (x2 * x2) := by ac_rfl
    have t3 : w2 * (w1 * (x1 * x1)) = w1 * w2 * (x1 * x1) := by ac_rfl
    have t4 : w2 * (w2 * (x2 * x2)) = w2 * w2 * (x2 * x2) := by ac_rfl
    rw [t1, t2, t3, t4]
    omega
  have sq_inner : (x1 - x2) * (x1 - x2) = x1 * x1 - 2 * (x1 * x2) + x2 * x2 := by
    simp only [Int.sub_mul, Int.mul_sub]
    have t1 : x2 * x1 = x1 * x2 := by ac_rfl
    rw [t1]
    omega
  have sq_exp :
      w1 * w2 * ((x1 - x2) * (x1 - x2)) =
      w1 * w2 * (x1 * x1) - 2 * (w1 * w2 * (x1 * x2)) + w1 * w2 * (x2 * x2) := by
    rw [sq_inner, Int.mul_add, Int.mul_sub]
    have t1 : w1 * w2 * (2 * (x1 * x2)) = 2 * (w1 * w2 * (x1 * x2)) := by ac_rfl
    rw [t1]
  rw [lhs_exp, rhs_exp, sq_exp]
  omega
