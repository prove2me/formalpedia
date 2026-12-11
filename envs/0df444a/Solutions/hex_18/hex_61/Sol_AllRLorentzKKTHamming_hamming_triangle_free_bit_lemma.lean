-- Prove2me | solution 1 for AllRLorentzKKTHamming.hamming_triangle_free_bit_lemma
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:46:11.196204+00:00
-- url     : https://prove2.me/submissions/a1d02a15-9cb2-49fc-938b-5e42f3fda6cb

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming
theorem solution (a b c : Bool) :
    (if a != b then 1 else 0) + (if b != c then 1 else 0) + (if c != a then 1 else 0) ≤ (2 : Nat) := by
  cases a <;> cases b <;> cases c <;> decide
