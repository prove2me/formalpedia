-- Prove2me | solution 1 for TrifferentV2.trifferent_recursive_three_halves_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:33:11.604371+00:00
-- url     : https://prove2.me/submissions/e0c0529e-d530-4fec-98b4-3a8d0c1246d5

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_3b.hex_56.Thm_TrifferentV2_sliceTails_sum_length
import Theorems.hex_43.hex_42.Thm_TrifferentV2_trifferent_recursive_two_slice_projection

open TrifferentV2 TrifferentV2.F9

theorem solution (n B : Nat) (hB : B ≥ 2)
    (hBound : ∀ D : List Word, IsTrifferentCode n D → D.length ≤ B)
    (C : List Word) (hC : IsTrifferentCode (n + 1) C) :
    2 * C.length ≤ 3 * B := by
  have pairBound : ∀ (a b : Sym), a ≠ b →
      (sliceTails a C).length + (sliceTails b C).length ≤ B := by
    intro a b hab
    by_cases hge3 : (sliceTails a C).length + (sliceTails b C).length ≥ 3
    · rcases trifferent_recursive_two_slice_projection n C hC a b hab hge3 with ⟨_, htr, hlen⟩
      have := hBound _ htr
      omega
    · omega
  have h01 := pairBound 0 1 (by decide)
  have h02 := pairBound 0 2 (by decide)
  have h12 := pairBound 1 2 (by decide)
  have hsum := sliceTails_sum_length n C hC.2.1
  omega
