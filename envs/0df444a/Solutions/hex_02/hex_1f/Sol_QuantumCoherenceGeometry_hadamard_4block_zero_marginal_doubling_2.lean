-- Prove2me | solution 2 for QuantumCoherenceGeometry.hadamard_4block_zero_marginal_doubling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:28:55.334512+00:00
-- url     : https://prove2.me/submissions/38b38dcf-6fd4-4bd6-8f73-81b7303fcee1

theorem solution (delta a b c d : Int)
    (hdelta : 0 < delta)
    (h1 : a ≤ -delta)
    (hrow : a + b = 0)
    (hcol : a + c = 0)
    (hcomp : a + b + c + d = 0) :
    delta ≤ -a ∧
    delta ≤ b ∧
    delta ≤ c ∧
    delta ≤ -d ∧
    4 * delta ≤ (-a) + b + c + (-d) ∧
    0 < (-a) + b + c + (-d) := by
  omega
