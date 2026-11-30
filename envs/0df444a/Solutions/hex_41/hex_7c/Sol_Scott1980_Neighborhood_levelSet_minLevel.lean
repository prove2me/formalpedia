-- Prove2me | solution 1 for Scott1980.Neighborhood.levelSet_minLevel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:48:59.154024+00:00
-- url     : https://prove2.me/submissions/4617797a-d057-4bf5-a332-807056941b21

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Theorems.hex_17.hex_ba.Thm_Scott1980_Neighborhood_isPeriodicMask_iff
import Theorems.hex_e3.hex_80.Thm_Scott1980_Neighborhood_minLevel_le
import Theorems.hex_1a.hex_c8.Thm_Scott1980_Neighborhood_minLevel_isPeriodicMask

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution (k m : ℕ) : levelSet (minLevel k m) (minMask k m) = levelSet k m := by
  have h := (isPeriodicMask_iff (minLevel_le k m)).1 (minLevel_isPeriodicMask k m)
  show levelSet (minLevel k m) (myModPow2 m (2 ^ minLevel k m)) = levelSet k m
  rw [levelSet_myModPow2, h]
end Scott1980.Neighborhood
