-- Prove2me | solution 2 for QuantumBiologicalClocks.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:11:22.709564+00:00
-- url     : https://prove2.me/submissions/c2b0eaaf-2093-46e8-bd2f-ec76462b23e5

theorem solution (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]
    exact Int.mul_nonneg hneg hneg
