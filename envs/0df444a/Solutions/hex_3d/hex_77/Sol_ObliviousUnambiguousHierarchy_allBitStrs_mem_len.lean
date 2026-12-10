-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.allBitStrs_mem_len
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:35:43.611383+00:00
-- url     : https://prove2.me/submissions/6a4b6fb7-dff0-4477-ae6b-bcad0e1862e5

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy
theorem solution : ∀ (n : Nat) (s : BitStr), s ∈ allBitStrs n → s.length = n := by
  intro n
  induction n with
  | zero => intro s hs; simp [allBitStrs] at hs; simp [hs]
  | succ n ih =>
    intro s hs
    simp only [allBitStrs, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [ih t ht]
