-- Prove2me | solution 1 for SignedLaplacianCore.prism_mod0_chain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:06.297375+00:00
-- url     : https://prove2.me/submissions/9bc67c8a-26b8-42d2-8f60-582a0ccd2ce0

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution (r : Nat) :
    2 ∣ (2 * chebC (2 * r)) := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
