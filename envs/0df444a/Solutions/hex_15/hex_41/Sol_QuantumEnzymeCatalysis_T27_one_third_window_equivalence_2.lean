-- Prove2me | solution 2 for QuantumEnzymeCatalysis.T27_one_third_window_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:06:03.326159+00:00
-- url     : https://prove2.me/submissions/1c30f02e-c47a-4280-a2e3-399dfedae4d0

theorem solution (A d : Int) :
    2 * (A * A - d * d) - A * (A * A + d * d) =
    A * A * (2 - A) - d * d * (2 + A) := by
  simp only [Int.mul_add, Int.mul_sub]
  have e1 : A * (A * A) = A * A * A := (Int.mul_assoc A A A).symm
  have e2 : 2 * (A * A) = A * A * 2 := Int.mul_comm 2 (A * A)
  have e3 : A * (d * d) = d * d * A := Int.mul_comm A (d * d)
  have e4 : 2 * (d * d) = d * d * 2 := Int.mul_comm 2 (d * d)
  rw [e1, e2, e3, e4]; omega
