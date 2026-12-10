-- Prove2me | solution 2 for ObliviousUnambiguousHierarchy.allBitStrs_length
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:41:47.690153+00:00
-- url     : https://prove2.me/submissions/73cadd67-9e4f-455c-b112-9ae0883d2403

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution (n : Nat) : (allBitStrs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allBitStrs, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega
