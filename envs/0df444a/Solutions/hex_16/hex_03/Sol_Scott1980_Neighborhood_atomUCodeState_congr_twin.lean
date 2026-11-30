-- Prove2me | solution 1 for Scott1980.Neighborhood.atomUCodeState_congr_twin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:06:24.817202+00:00
-- url     : https://prove2.me/submissions/08b3015f-27f0-4e11-bd25-4f781f6f360d

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_bf.hex_58.Thm_Scott1980_Neighborhood_atomUCodeState_congr
import Theorems.hex_35.hex_18.Thm_Scott1980_Neighborhood_deltaOf_add_two_pow_of_lt
import Theorems.hex_ab.hex_45.Thm_Scott1980_Neighborhood_deltaOf_mod_two_pow_of_lt

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution (n k : ℕ) :
    atomUPos P n (k % 2 ^ n + 2 ^ n) = atomUPos P n k ∧
      atomUNeg P n (k % 2 ^ n + 2 ^ n) = atomUNeg P n k ∧
      atomUCode P n (k % 2 ^ n + 2 ^ n) = atomUCode P n k := by
  have hagree : ∀ i < n, deltaOf (k % 2 ^ n + 2 ^ n) i = deltaOf k i := by
    intro i hi
    rw [deltaOf_add_two_pow_of_lt _ hi, deltaOf_mod_two_pow_of_lt hi]
  exact atomUCodeState_congr P hagree
end Scott1980.Neighborhood
