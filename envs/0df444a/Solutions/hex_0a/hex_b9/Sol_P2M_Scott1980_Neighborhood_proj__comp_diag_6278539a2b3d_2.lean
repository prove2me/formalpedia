-- Prove2me | solution 2 for P2M_Scott1980_Neighborhood_proj__comp_diag_6278539a2b3d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:28:48.222649+00:00
-- url     : https://prove2.me/submissions/163ce91d-08c9-4fce-ab7f-9eafbcdea5dc

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7b.hex_f9.Def_Scott1980_Neighborhood_Exercise314
import Theorems.hex_85.hex_8e.Thm_P2M_Scott1980_Neighborhood_proj__comp_paired_2f141371fcb4


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood
theorem _root_.solution : (proj₁ V V).comp (diag V) = idMap V :=
  proj₁_comp_paired (idMap V) (idMap V)
end Scott1980.Neighborhood
