-- Prove2me | solution 1 for KSumFreeDilatesSharp.mem_append_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:21:07.365605+00:00
-- url     : https://prove2.me/submissions/e8e094c3-50a6-434e-ba94-92da6dfe3791

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution {α : Type} (z : α) : ∀ (l1 l2 : List α),
    z ∈ l1 ++ l2 ↔ z ∈ l1 ∨ z ∈ l2
  | [], l2 => ⟨fun h => Or.inr h, fun h => by cases h with | inl h => cases h | inr h => exact h⟩
  | x :: xs, l2 => by
    constructor
    · intro h
      cases h with
      | head => exact Or.inl (List.Mem.head _)
      | tail _ h2 =>
        cases (solution z xs l2).mp h2 with
        | inl hl => exact Or.inl (List.Mem.tail _ hl)
        | inr hr => exact Or.inr hr
    · intro h
      cases h with
      | inl hl =>
        cases hl with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail _ ((solution z xs l2).mpr (Or.inl htl))
      | inr hr =>
        exact List.Mem.tail _ ((solution z xs l2).mpr (Or.inr hr))
