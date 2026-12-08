-- Prove2me | solution 1 for SignedLaplacianCore.chebB_sample
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:21.213341+00:00
-- url     : https://prove2.me/submissions/8c7c949e-a046-43fe-9147-a9518847f866

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution : chebB 0 = 1 ∧ chebB 1 = 3 ∧ chebB 2 = 11 ∧ chebB 3 = 41 ∧ chebB 4 = 153 := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
