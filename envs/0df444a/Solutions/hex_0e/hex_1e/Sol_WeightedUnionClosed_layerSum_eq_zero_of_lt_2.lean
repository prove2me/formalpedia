-- Prove2me | solution 2 for WeightedUnionClosed.layerSum_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:39:53.059858+00:00
-- url     : https://prove2.me/submissions/47ce16a5-8cfe-48b0-be62-12fc67ab132a

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (prev : Nat) (levels : List Nat) (x : Nat)
    (hlt : ∀ t ∈ levels, x < t) : layerSum prev levels x = 0 := by
  induction levels generalizing prev with
  | nil => rfl
  | cons t ts ih =>
    unfold layerSum
    have ht : x < t := hlt t (List.Mem.head ts)
    have hnot : ¬ (t ≤ x) := by omega
    have hts : ∀ s ∈ ts, x < s := fun s hs => hlt s (List.Mem.tail t hs)
    simp [hnot, ih t hts]
