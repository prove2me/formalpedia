-- Prove2me | solution 1 for SkewTournamentSNFCore.even_tourn_rank
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:02:52.236799+00:00
-- url     : https://prove2.me/submissions/7a62b3f1-98e3-4985-a679-b0a069ff1256


theorem solution (k : Nat) : 2 * k = k + k := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
