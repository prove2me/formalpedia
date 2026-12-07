-- Prove2me | solution 1 for Antidistinguishability.boundA_crossing_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:50:55.059924+00:00
-- url     : https://prove2.me/submissions/c61b2979-e456-40a1-bf84-2317138f009e

namespace Antidistinguishability

private theorem int_sq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcm : y * x = x * y := by ac_rfl
  omega

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcm : y * x = x * y := by ac_rfl
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (t : Int) :
    2 * ((2 + 2 * t) * (2 + 2 * t)) + (1 - 5 * t) * (1 - 5 * t) - 9
      = 6 * t + 33 * (t * t) := by
  rw [int_sq_add 2 (2 * t), int_sq_sub 1 (5 * t)]
  have a1 : (2 * t) * (2 * t) = 4 * (t * t) := by
    calc (2 * t) * (2 * t) = (2 * 2) * (t * t) := by ac_rfl
      _ = 4 * (t * t) := rfl
  have a2 : 2 * (2 * t) = 4 * t := by
    calc 2 * (2 * t) = (2 * 2) * t := (Int.mul_assoc 2 2 t).symm
      _ = 4 * t := rfl
  have b1 : (5 * t) * (5 * t) = 25 * (t * t) := by
    calc (5 * t) * (5 * t) = (5 * 5) * (t * t) := by ac_rfl
      _ = 25 * (t * t) := rfl
  have b2 : 1 * (5 * t) = 5 * t := Int.one_mul _
  have c1 : (2 : Int) * 2 = 4 := rfl
  have c2 : (1 : Int) * 1 = 1 := rfl
  rw [a1, a2, b1, b2, c1, c2]
  omega
