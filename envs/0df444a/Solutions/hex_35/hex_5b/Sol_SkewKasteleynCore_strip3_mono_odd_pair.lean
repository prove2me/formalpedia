-- Prove2me | solution 1 for SkewKasteleynCore.strip3_mono_odd_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:09:17.692734+00:00
-- url     : https://prove2.me/submissions/da6aa9c8-38df-40a3-945c-6301598c1043

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (m : Nat) :
    strip3 m ≤ strip3 (m + 1) ∧ strip3 m % 2 = 1 ∧ strip3 (m + 1) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨hle, h0, h1⟩
    have h : strip3 (k + 1 + 1) = 4 * strip3 (k + 1) - strip3 k := rfl
    rw [h]
    refine ⟨by omega, h1, by omega⟩
