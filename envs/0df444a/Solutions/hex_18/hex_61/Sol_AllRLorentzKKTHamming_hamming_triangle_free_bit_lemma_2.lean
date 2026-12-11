-- Prove2me | solution 2 for AllRLorentzKKTHamming.hamming_triangle_free_bit_lemma
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:47:14.183161+00:00
-- url     : https://prove2.me/submissions/f5eff07f-9e8e-40f0-87bd-03ff07b77ede

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT

open AllRLorentzKKTHamming

theorem solution (a b c : Bool) :
    (if a != b then 1 else 0) + (if b != c then 1 else 0) + (if c != a then 1 else 0) ≤ (2 : Nat) := by
  cases a <;> cases b <;> cases c <;> decide
