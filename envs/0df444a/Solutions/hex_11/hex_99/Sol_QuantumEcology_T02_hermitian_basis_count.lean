-- Prove2me | solution 1 for QuantumEcology.T02_hermitian_basis_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:13:25.67838+00:00
-- url     : https://prove2.me/submissions/80ad7721-f228-4b94-b9d4-99d04c3ea77f

theorem solution (d : Int) :
    d + d * (d - 1) = d * d := by
  rw [Int.mul_sub, Int.mul_one]
  omega
