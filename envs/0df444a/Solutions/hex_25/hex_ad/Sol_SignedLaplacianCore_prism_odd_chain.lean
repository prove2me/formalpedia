-- Prove2me | solution 1 for SignedLaplacianCore.prism_odd_chain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:07.594635+00:00
-- url     : https://prove2.me/submissions/03d75446-c5ec-427d-b3aa-19f6b538ffd3

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution (r : Nat) :
    chebB r ∣ (24 * chebB r) := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
