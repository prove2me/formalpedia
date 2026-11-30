-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise512.whileMap_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:04.45012+00:00
-- url     : https://prove2.me/submissions/cbbbad2c-bbbc-4be1-a25f-eac628297aff

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_13.hex_d5.Def_Scott1980_Neighborhood_Exercise512
import Theorems.hex_b5.hex_55.Thm_Scott1980_Neighborhood_Exercise512_whileMap_rec
import Theorems.hex_e4.hex_69.Thm_Scott1980_Neighborhood_Exercise326_cond_false


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise512
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Exercise326 (cond TD)
variable {α : Type*} (V : NeighborhoodSystem α)
  (p : ApproximableMap V TD) (f : ApproximableMap V V)
namespace Scott1980.Neighborhood.Exercise512
theorem _root_.solution {x : V.Element} (hx : p.toElementMap x = Example23.falseElt) :
    (whileMap V p f).toElementMap x = x := by
  rw [whileMap_rec, hx, Exercise326.cond_false]
end Scott1980.Neighborhood.Exercise512
