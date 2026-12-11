-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T18_critical_km1_1_exact_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:04:03.410851+00:00
-- url     : https://prove2.me/submissions/d4aa6520-ad02-468c-b721-efeef77fc39b

theorem solution (s : Int) :
    256 * ((s + 1) * (s + 1)) - 256 * (s * (s + 2)) = 256 := by
  have sq1 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have e2 : s * (s + 2) = s * s + 2 * s := by
    rw [Int.mul_add, Int.mul_comm s 2]
  rw [sq1, e2]; omega
