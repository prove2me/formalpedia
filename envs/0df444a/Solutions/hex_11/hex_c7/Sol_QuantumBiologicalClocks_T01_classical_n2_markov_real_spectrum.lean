-- Prove2me | solution 1 for QuantumBiologicalClocks.T01_classical_n2_markov_real_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:12:19.34028+00:00
-- url     : https://prove2.me/submissions/571c89c9-089e-4b60-b678-2f356ba6550c

theorem solution (k1 k2 : Int) :
    (-(k1 + k2)) * (-(k1 + k2)) - 4 * 0 = (k1 + k2) * (k1 + k2) := by
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  omega
