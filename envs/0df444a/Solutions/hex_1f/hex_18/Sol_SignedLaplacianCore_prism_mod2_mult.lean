-- Prove2me | solution 1 for SignedLaplacianCore.prism_mod2_mult
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:11.03525+00:00
-- url     : https://prove2.me/submissions/54ba2b98-8f0c-44ec-90aa-3bd58bc7faee

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution (r : Nat) :
    (8 * r + 2) + 2 = 2 * (4 * r + 2) := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
