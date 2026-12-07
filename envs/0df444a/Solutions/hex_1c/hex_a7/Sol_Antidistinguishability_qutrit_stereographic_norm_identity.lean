-- Prove2me | solution 1 for Antidistinguishability.qutrit_stereographic_norm_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:52:16.796275+00:00
-- url     : https://prove2.me/submissions/1c041300-94b8-49c7-8aa2-4cb9d4e6563d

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
theorem solution (u v : Int) :
    (1 - u * u - v * v) * (1 - u * u - v * v) + (2 * u) * (2 * u) + (2 * v) * (2 * v)
      = (1 + u * u + v * v) * (1 + u * u + v * v) := by
  rw [int_sq_sub (1 - u * u) (v * v), int_sq_sub 1 (u * u),
      int_sq_add (1 + u * u) (v * v), int_sq_add 1 (u * u)]
  have e1 : 1 * (u * u) = u * u := Int.one_mul _
  have e2 : (1 - u * u) * (v * v) = v * v - (u * u) * (v * v) := by
    rw [Int.sub_mul, Int.one_mul]
  have e3 : (1 + u * u) * (v * v) = v * v + (u * u) * (v * v) := by
    rw [Int.add_mul, Int.one_mul]
  have e4 : (2 * u) * (2 * u) = 4 * (u * u) := by
    calc (2 * u) * (2 * u) = (2 * 2) * (u * u) := by ac_rfl
      _ = 4 * (u * u) := rfl
  have e5 : (2 * v) * (2 * v) = 4 * (v * v) := by
    calc (2 * v) * (2 * v) = (2 * 2) * (v * v) := by ac_rfl
      _ = 4 * (v * v) := rfl
  have e6 : (1 : Int) * 1 = 1 := rfl
  rw [e1, e2, e3, e4, e5, e6]
  omega
