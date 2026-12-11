-- Prove2me | solution 1 for QuantumMorphogenesis.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:17:02.750027+00:00
-- url     : https://prove2.me/submissions/534e2c82-ed8b-4e46-90dd-5cd30bab7c4b

theorem solution (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega
