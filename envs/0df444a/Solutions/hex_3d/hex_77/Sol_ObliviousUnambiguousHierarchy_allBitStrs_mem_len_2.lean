-- Prove2me | solution 2 for ObliviousUnambiguousHierarchy.allBitStrs_mem_len
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:42:15.075148+00:00
-- url     : https://prove2.me/submissions/aba501c2-6c09-48cf-aca0-9f90fa45dfa2

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution : ∀ (n : Nat) (s : BitStr), s ∈ allBitStrs n → s.length = n
  | 0, s, h => by simp [allBitStrs] at h; rw [h]; rfl
  | n + 1, s, h => by
      simp only [allBitStrs, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · simp [solution n t ht]
      · simp [solution n t ht]
