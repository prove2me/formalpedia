-- Prove2me | solution 1 for SignedLaplacianCore.biclique_bal_even_chain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:22.546766+00:00
-- url     : https://prove2.me/submissions/2022cd9f-4fa1-4d34-81a2-297b3fd2dc63

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution (k : Nat) :
    (2 * k) ∣ ((2 * k) * (2 * k - 1) * (2 * k - 1)) := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
