-- Prove2me | solution 1 for QuantumAllostery.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:12:28.917296+00:00
-- url     : https://prove2.me/submissions/365e7f09-d31c-40b0-828e-4bc9337cba06

theorem solution (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega
