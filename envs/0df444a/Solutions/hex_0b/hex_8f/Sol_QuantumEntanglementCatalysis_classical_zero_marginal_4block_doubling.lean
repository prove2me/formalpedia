-- Prove2me | solution 1 for QuantumEntanglementCatalysis.classical_zero_marginal_4block_doubling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:33:37.487892+00:00
-- url     : https://prove2.me/submissions/a727889d-9ad0-44d6-a6a7-f17ba8f1ea32

theorem solution (a s12 s21 s22 : Int)
    (ha : 0 < a) (hrow1 : a + s12 = 0) (hcol1 : a + s21 = 0) (htot : a + s12 + s21 + s22 = 0) :
    s12 = -a ∧ s21 = -a ∧ s22 = a ∧
    a + (-s12) + (-s21) + s22 = 4 * a ∧
    2 * a < 4 * a := by
  omega
