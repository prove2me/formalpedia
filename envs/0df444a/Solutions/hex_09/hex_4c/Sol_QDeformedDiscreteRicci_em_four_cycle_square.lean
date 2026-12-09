-- Prove2me | solution 1 for QDeformedDiscreteRicci.em_four_cycle_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:13:34.886574+00:00
-- url     : https://prove2.me/submissions/e9532488-3597-4584-8287-6aca4c0b906d

theorem solution (th1 th2 u v : Int) :
    (th2 - th1) * (u * u) + (th1 - th2) * (v * v) + 2 * (th1 * u * (u - v) + th2 * v * (v - u))
      = (th1 + th2) * ((u - v) * (u - v)) := by
  have h1 : th1 * u * (u - v) = th1 * (u * u) - th1 * (u * v) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  have h2 : th2 * v * (v - u) = th2 * (v * v) - th2 * (u * v) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc, Int.mul_comm v u]
  have h3 : (th2 - th1) * (u * u) = th2 * (u * u) - th1 * (u * u) := Int.sub_mul _ _ _
  have h4 : (th1 - th2) * (v * v) = th1 * (v * v) - th2 * (v * v) := Int.sub_mul _ _ _
  have h5 : (th1 + th2) * ((u - v) * (u - v))
      = (th1 + th2) * (u * u) + (th1 + th2) * (v * v) - 2 * ((th1 + th2) * (u * v)) := by
    have sq : (u - v) * (u - v) = u * u + v * v - 2 * (u * v) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
    have c2 : (th1 + th2) * (2 * (u * v)) = 2 * ((th1 + th2) * (u * v)) := by
      rw [← Int.mul_assoc, Int.mul_comm (th1 + th2) 2, Int.mul_assoc]
    rw [sq, Int.mul_sub, Int.mul_add, c2]
  rw [h1, h2, h3, h4, h5]
  rw [Int.add_mul, Int.add_mul, Int.add_mul]
  omega
