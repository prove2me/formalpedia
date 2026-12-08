-- Prove2me | solution 1 for SkewTournamentSNFCore.even_order_det_odd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:02:55.075698+00:00
-- url     : https://prove2.me/submissions/6603a538-d674-45c8-a799-d5e29406c631


theorem solution (k : Nat) (hk : 1 <= k) : (2 * k - 1) % 2 = 1 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
