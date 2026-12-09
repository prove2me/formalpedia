-- Prove2me | solution 1 for DistanceLaplacianSNFCore.gcd_four_mod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:53:17.665462+00:00
-- url     : https://prove2.me/submissions/582a37a3-963a-4559-a1c5-c995f2906444

theorem solution (x : Nat) : Nat.gcd 4 x = Nat.gcd 4 (x % 4) := by
  rw [Nat.gcd_rec 4 x, Nat.gcd_comm]
