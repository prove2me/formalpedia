-- Prove2me | solution 1 for WeightedUnionClosed.strictChain_lt_all
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:39:12.618192+00:00
-- url     : https://prove2.me/submissions/435b5a24-8eb2-4d36-8c90-72ae2e71abf4

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (prev : Nat) (levels : List Nat) (hc : StrictChain prev levels) :
    ∀ t ∈ levels, prev < t := by
  induction levels generalizing prev with
  | nil => intro t ht; simp at ht
  | cons a ts ih =>
    obtain ⟨h1, h2⟩ := hc
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact h1
    · exact Nat.lt_trans h1 (ih a h2 t h)
