-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.allBitStrs_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:35:44.596416+00:00
-- url     : https://prove2.me/submissions/d60b877f-e59b-4d64-9bf3-98e65b236279

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy
theorem solution (n : Nat) : (allBitStrs n).length = 2 ^ n := by
  induction n with
  | zero => simp [allBitStrs]
  | succ n ih => simp [allBitStrs, ih, Nat.pow_succ]; omega
