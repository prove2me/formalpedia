-- Prove2me | solution 1 for SkewTournamentSNFCore.join_augment_dim
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:02:49.577508+00:00
-- url     : https://prove2.me/submissions/88cf59cd-5cd9-4d1c-9305-5fee55663853


theorem solution (n1 n2 : Nat) : 2 + (n1 + n2) = n1 + n2 + 2 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
