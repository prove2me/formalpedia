-- Prove2me | solution 1 for QuantumCRNT.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:34:21.581108+00:00
-- url     : https://prove2.me/submissions/a75036ca-2269-4e1a-a925-ce956aa94f89

theorem solution (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    have heq : (-a) * (-a) = a * a := by rw [Int.neg_mul_neg]
    omega
