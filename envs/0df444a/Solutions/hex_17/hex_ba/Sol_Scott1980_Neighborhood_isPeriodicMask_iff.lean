-- Prove2me | solution 1 for Scott1980.Neighborhood.isPeriodicMask_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:11.727701+00:00
-- url     : https://prove2.me/submissions/d635d3ed-8de3-405c-8d5e-273f05e75d13

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Theorems.hex_e1.hex_fb.Thm_Scott1980_Neighborhood_isPeriodicMask_eq_one_iff
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution {k j m : ℕ} (hj : j ≤ k) :
    isPeriodicMask k j m = 1 ↔ levelSet k m = levelSet j m := by
  rw [isPeriodicMask_eq_one_iff]
  constructor
  · intro h
    have h1 :
        levelSet k (myUpsample j k (myModPow2 m (2 ^ j))) = levelSet k (myModPow2 m (2 ^ k)) := by
      rw [h]
    rw [levelSet_myUpsample hj, levelSet_myModPow2, levelSet_myModPow2] at h1
    exact h1.symm
  · intro h
    apply levelSet_inj_of_lt (myUpsample_lt _ _ _) (myModPow2_lt _ _)
    rw [levelSet_myUpsample hj, levelSet_myModPow2, levelSet_myModPow2]
    exact h.symm
end Scott1980.Neighborhood
