-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T17_saturation_transition_slope_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:03:46.838941+00:00
-- url     : https://prove2.me/submissions/a6e6f81e-a921-40c7-a0e4-80391be6b91e

theorem solution (k : Int) :
    -(k * (k * k)) - 3 * (k * k) + k * (k + 1) - k + (k + 1) * (k + 1) - (k + 1) + 1 =
    ((k + 1) * (k + 1)) * (1 - k) := by
  have sq1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  rw [sq1]
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
  have e1 : k * k * k = k * (k * k) := Int.mul_assoc k k k
  have e2 : 2 * k * k = 2 * (k * k) := Int.mul_assoc 2 k k
  rw [e1, e2]; omega
