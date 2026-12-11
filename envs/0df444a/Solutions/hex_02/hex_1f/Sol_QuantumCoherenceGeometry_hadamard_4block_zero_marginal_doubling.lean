-- Prove2me | solution 1 for QuantumCoherenceGeometry.hadamard_4block_zero_marginal_doubling
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:21:21.319452+00:00
-- url     : https://prove2.me/submissions/e40c106e-a0dc-418c-a32f-91903ee8c060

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
