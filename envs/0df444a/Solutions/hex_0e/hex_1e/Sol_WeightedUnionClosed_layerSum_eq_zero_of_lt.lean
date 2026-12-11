-- Prove2me | solution 1 for WeightedUnionClosed.layerSum_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:39:17.014706+00:00
-- url     : https://prove2.me/submissions/2f56dbde-321e-4532-a894-4bcef9517ad1

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem solution (prev : Nat) (levels : List Nat) (x : Nat)
    (hlt : ∀ t ∈ levels, x < t) : layerSum prev levels x = 0 := by
  induction levels generalizing prev with
  | nil => rfl
  | cons a ts ih =>
    have h1 : x < a := hlt a (List.mem_cons_self ..)
    have h2 : ¬ a ≤ x := Nat.not_le.mpr h1
    simp only [layerSum, h2, if_false]
    rw [ih a (fun t ht => hlt t (List.mem_cons_of_mem _ ht))]
