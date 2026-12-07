-- Prove2me | solution 1 for NonlinearChoiAndo.lagrange_rank2_wedge_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:20:55.742635+00:00
-- url     : https://prove2.me/submissions/ae483288-bf73-42c3-b750-8c7e7f450635

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (a b c d : Int) :
    let n1 := a * a + b * b
    let n2 := c * c + d * d
    let dot := a * c + b * d
    let det := a * d - b * c
    n1 * n1 + n2 * n2 - 2 * (dot * dot) = (n1 - n2) * (n1 - n2) + 2 * (det * det) := by
  dsimp only
  have e_adbc : a * d * (b * c) = a * c * (b * d) := by
    calc a * d * (b * c)
        = a * (d * (b * c)) := Int.mul_assoc a d (b * c)
      _ = a * (b * (d * c)) := by rw [Int.mul_left_comm d b c]
      _ = a * (b * (c * d)) := by rw [Int.mul_comm d c]
      _ = a * (c * (b * d)) := by rw [Int.mul_left_comm b c d]
      _ = a * c * (b * d) := (Int.mul_assoc a c (b * d)).symm
  have hd : (a * a + b * b) * (c * c + d * d) =
      (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) := by
    have hL : (a * a + b * b) * (c * c + d * d) =
        (a * a) * (c * c) + (a * a) * (d * d) + (b * b) * (c * c) + (b * b) * (d * d) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hdot : (a * c + b * d) * (a * c + b * d) =
        (a * a) * (c * c) + 2 * ((a * c) * (b * d)) + (b * b) * (d * d) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have e1 : a * c * (a * c) = a * a * (c * c) := by
        rw [Int.mul_assoc, Int.mul_left_comm c a c, ← Int.mul_assoc]
      have e2 : b * d * (b * d) = b * b * (d * d) := by
        rw [Int.mul_assoc, Int.mul_left_comm d b d, ← Int.mul_assoc]
      have e3 : b * d * (a * c) = a * c * (b * d) := Int.mul_comm _ _
      rw [e1, e2, e3]; omega
    have hdet : (a * d - b * c) * (a * d - b * c) =
        (a * a) * (d * d) - 2 * ((a * c) * (b * d)) + (b * b) * (c * c) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : a * d * (a * d) = a * a * (d * d) := by
        rw [Int.mul_assoc, Int.mul_left_comm d a d, ← Int.mul_assoc]
      have e2 : b * c * (b * c) = b * b * (c * c) := by
        rw [Int.mul_assoc, Int.mul_left_comm c b c, ← Int.mul_assoc]
      have e4 : b * c * (a * d) = a * d * (b * c) := Int.mul_comm _ _
      rw [e1, e2, e4, e_adbc]; omega
    rw [hL, hdot, hdet]; omega
  have hsq : (a * a + b * b - (c * c + d * d)) * (a * a + b * b - (c * c + d * d)) =
      (a * a + b * b) * (a * a + b * b) - 2 * ((a * a + b * b) * (c * c + d * d)) +
      (c * c + d * d) * (c * c + d * d) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (c * c + d * d) (a * a + b * b)]
    omega
  rw [hsq, hd]; omega
