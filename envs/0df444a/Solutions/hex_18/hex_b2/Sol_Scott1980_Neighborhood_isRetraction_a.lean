-- Prove2me | solution 1 for Scott1980.Neighborhood.isRetraction_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:48.488938+00:00
-- url     : https://prove2.me/submissions/f6210348-b362-4540-a18b-2ca1ef9e35e2

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Theorems.hex_79.hex_a5.Thm_Scott1980_Neighborhood_a_bot
import Theorems.hex_a1.hex_e2.Thm_Scott1980_Neighborhood_a_of_ne_bot
import Theorems.hex_0a.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_ext_of_toElementMap
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α : Type*} {D : NeighborhoodSystem α}
variable (u : D.Element) (hu : u ≠ D.bot)
namespace Scott1980.Neighborhood
theorem _root_.solution (hu : u ≠ D.bot) : IsRetraction (a u) := by
  apply ext_of_toElementMap
  intro x
  rw [toElementMap_comp]
  by_cases hx : x = D.bot
  · subst hx; rw [a_bot, a_bot]
  · rw [a_of_ne_bot u hx, a_of_ne_bot u hu]
end Scott1980.Neighborhood
