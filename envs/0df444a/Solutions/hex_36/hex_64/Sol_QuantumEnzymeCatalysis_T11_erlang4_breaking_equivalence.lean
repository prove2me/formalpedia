-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T11_erlang4_breaking_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:02:11.970238+00:00
-- url     : https://prove2.me/submissions/afdb89c1-f906-49ad-a270-1246e9dca229

theorem solution (A d : Int) :
    3 * (A * A * (A + 2) + (A - 2) * (d * d)) - 8 * (A * (A * A + d * d)) =
    A * A * (6 - 5 * A) - d * d * (6 + 5 * A) := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
  have e1 : A * A * A = A * (A * A) := Int.mul_assoc A A A
  have e2 : A * A * 2 = 2 * (A * A) := Int.mul_comm (A * A) 2
  have e3 : A * A * 6 = 6 * (A * A) := Int.mul_comm (A * A) 6
  have e4 : A * A * (5 * A) = 5 * (A * (A * A)) := by
    rw [← Int.mul_assoc, Int.mul_comm (A * A) 5, Int.mul_assoc, Int.mul_assoc]
  have e5 : d * d * 6 = 6 * (d * d) := Int.mul_comm (d * d) 6
  have e6 : d * d * (5 * A) = 5 * (A * (d * d)) := by
    rw [← Int.mul_assoc, Int.mul_comm (d * d) 5, Int.mul_assoc, Int.mul_comm (d * d) A]
  rw [e1, e2, e3, e4, e5, e6]; omega
