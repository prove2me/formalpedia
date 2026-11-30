-- Prove2me | solution 1 for Scott1980.Neighborhood.myTestBit_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:48:01.430778+00:00
-- url     : https://prove2.me/submissions/fdb20740-b67f-4eff-a390-dbca3b7edeec

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (m ℓ : ℕ) : myTestBit m ℓ ≤ 1 := by
  unfold myTestBit
  rcases Nat.mod_two_eq_zero_or_one (myDivPow2 m ℓ) with h | h <;> omega
end Scott1980.Neighborhood
