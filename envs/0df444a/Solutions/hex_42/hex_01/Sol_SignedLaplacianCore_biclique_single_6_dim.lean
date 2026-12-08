-- Prove2me | solution 1 for SignedLaplacianCore.biclique_single_6_dim
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:23.981492+00:00
-- url     : https://prove2.me/submissions/5c4fc2c3-1eaf-460c-a3e9-3a0812f1365d

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution (a b : Nat) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (a - 3) + (b - 3) + 6 = a + b := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
