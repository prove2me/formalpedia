-- Prove2me | solution 1 for SkewTournamentSNFCore.odd_tourn_rank_nullity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:02:46.742975+00:00
-- url     : https://prove2.me/submissions/33440936-8c40-48e4-a590-3d03d90d2ab6


theorem solution (k : Nat) : (2 * k) + 1 = 2 * k + 1 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
