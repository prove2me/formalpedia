-- Prove2me | solution 1 for QuantumEpigenetics.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:58:19.938132+00:00
-- url     : https://prove2.me/submissions/4da06564-eec0-433b-bf78-450298773f39

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h1 : x ≤ 0 := by omega
    have h2 : 0 ≤ -x := by omega
    have h3 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h3]
    exact Int.mul_nonneg h2 h2
