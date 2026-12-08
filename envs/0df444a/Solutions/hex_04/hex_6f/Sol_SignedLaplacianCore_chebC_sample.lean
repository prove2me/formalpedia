-- Prove2me | solution 1 for SignedLaplacianCore.chebC_sample
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:19.893481+00:00
-- url     : https://prove2.me/submissions/ceab3fb8-a53f-4707-98f5-e587f5363f62

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution : chebC 0 = 1 ∧ chebC 1 = 2 ∧ chebC 2 = 7 ∧ chebC 3 = 26 ∧ chebC 4 = 97 := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
