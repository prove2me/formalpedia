-- Prove2me | solution 1 for DistanceLaplacianSNFCore.split_gcd_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:51:04.709891+00:00
-- url     : https://prove2.me/submissions/1b5d9ae8-c19f-48fd-80c5-55408ac64101

theorem solution (a b : Nat) : Nat.gcd (a + b) (a + 2 * b) = Nat.gcd a b := by
  have h1 : a + 2 * b = b + (a + b) := by omega
  rw [h1, Nat.gcd_add_self_right, Nat.gcd_add_self_left]
