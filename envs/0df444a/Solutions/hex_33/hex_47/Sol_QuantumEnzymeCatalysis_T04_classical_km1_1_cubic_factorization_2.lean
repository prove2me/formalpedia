-- Prove2me | solution 2 for QuantumEnzymeCatalysis.T04_classical_km1_1_cubic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:00:25.704408+00:00
-- url     : https://prove2.me/submissions/fdcdacde-ab54-4742-8c6b-327f4b3e3102

theorem solution (s : Int) :
    s * (s * s) - 3 * s - 2 = (s - 2) * ((s + 1) * (s + 1)) := by
  have sq1 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  rw [sq1]
  simp only [Int.sub_mul, Int.mul_add, Int.mul_one]
  have e1 : s * (2 * s) = 2 * (s * s) := by rw [← Int.mul_assoc, Int.mul_comm s 2, Int.mul_assoc]
  have e2 : 2 * (2 * s) = 4 * s := by omega
  rw [e1, e2]; omega
