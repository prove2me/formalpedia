-- Prove2me | solution 1 for SimplicialBrouwer.suspension_cone_excess_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:43:13.497097+00:00
-- url     : https://prove2.me/submissions/ae88f550-9459-46d5-a1a2-7245eab9c4aa

import Definitions.hex_15.hex_22.Def_SimplicialBrouwerCore_8BWBY5

open SimplicialBrouwer

theorem solution (r k : Int) :
    4 * (k * (k + r)) - (r + 1) * (k * (k + 1)) =
      (3 - r) * (k * k) + (3 * r - 1) * k := by
  have p1 : 4 * (k * (k + r)) = 4 * (k * k) + 4 * (r * k) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_comm k r]
  have p2 : (r + 1) * (k * (k + 1)) = r * (k * k) + (k * k) + r * k + k := by
    rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.one_mul, Int.mul_add]
    omega
  have p3 : (3 - r) * (k * k) = 3 * (k * k) - r * (k * k) := Int.sub_mul 3 r (k * k)
  have p4 : (3 * r - 1) * k = 3 * (r * k) - k := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc 3 r k]
  rw [p1, p2, p3, p4]
  omega
