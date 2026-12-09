-- Prove2me | solution 1 for HammingJohnsonCore.rook_2r_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:29:54.791138+00:00
-- url     : https://prove2.me/submissions/50544e81-adbd-41ca-8b3a-18ca9f9cff1f

theorem solution (q : Nat) (hq : 4 ≤ q) :
    2 * (2 * (q - 1) + 1) ≤ q * q := by
  have h : 4 * q ≤ q * q := Nat.mul_le_mul_right q hq
  omega
