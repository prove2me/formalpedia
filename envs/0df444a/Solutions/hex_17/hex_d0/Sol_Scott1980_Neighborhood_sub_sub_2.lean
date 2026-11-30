-- Prove2me | solution 2 for Scott1980.Neighborhood.sub_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:00.197787+00:00
-- url     : https://prove2.me/submissions/5bc2d3d8-4728-4d15-b7d6-c3dd512f0cea

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Theorems.hex_1e.hex_d8.Thm_Scott1980_Neighborhood_fixedNbhd_sub

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution (f : ApproximableMap E E) : sub (sub f) = sub f := by
  unfold sub
  congr 1
  exact fixedNbhd_sub f
end Scott1980.Neighborhood
