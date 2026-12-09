-- Prove2me | solution 1 for QuantumDivergenceSynchronization.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:40:09.648024+00:00
-- url     : https://prove2.me/submissions/556bc5c6-cfa0-4935-b5b8-eba6449df3c1

theorem solution (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← heq]
    exact Int.mul_nonneg hneg hneg
