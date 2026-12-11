-- Prove2me | solution 2 for WeightedUnionClosed.strictChain_lt_all
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:40:04.555022+00:00
-- url     : https://prove2.me/submissions/fbd31142-c872-4858-a5c4-5a0e18f637ac

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (prev : Nat) (levels : List Nat) (hc : StrictChain prev levels) :
    ∀ t ∈ levels, prev < t := by
  induction levels generalizing prev with
  | nil => intro t ht; cases ht
  | cons a ts ih =>
    intro t ht
    rcases hc with ⟨hpa, hts⟩
    cases ht with
    | head => exact hpa
    | tail _ hmem => exact Nat.lt_trans hpa (ih a hts t hmem)
