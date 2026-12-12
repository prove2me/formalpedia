-- Prove2me | solution 1 for QuditBH.walk_exponent_strict_d3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:47.028636+00:00
-- url     : https://prove2.me/submissions/e67f648e-6232-4016-a7bd-7effb9974352

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (d : Nat) (hd : 3 <= d) :
    d * d + 4 * d + 3 <= 4 * walkM d * (walkK d + 2) := by
  obtain ⟨t, ht | ht⟩ : ∃ t, d = 2 * t ∨ d = 2 * t + 1 := ⟨d / 2, by omega⟩
  · subst ht
    have hm : walkM (2 * t) = t + 1 := by unfold walkM; split <;> omega
    have hk : walkK (2 * t) + 2 = t + 1 := by unfold walkK; rw [hm]; omega
    rw [hk, hm]
    grind
  · subst ht
    have hm : walkM (2 * t + 1) = t + 1 := by unfold walkM; split <;> omega
    have hk : walkK (2 * t + 1) + 2 = t + 2 := by unfold walkK; rw [hm]; omega
    rw [hk, hm]
    grind
