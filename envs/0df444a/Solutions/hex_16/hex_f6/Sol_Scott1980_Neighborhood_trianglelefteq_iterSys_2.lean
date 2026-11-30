-- Prove2me | solution 2 for Scott1980.Neighborhood.trianglelefteq_iterSys
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:27:19.086251+00:00
-- url     : https://prove2.me/submissions/6a47ef40-19ea-4b5f-8d22-db1665b5442a

import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_2f.hex_4d.Def_Scott1980_Neighborhood_Exercise618
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Theorems.hex_b6.hex_e2.Thm_Scott1980_Neighborhood_head_comp_embedIntoPow
import Theorems.hex_da.hex_82.Thm_Scott1980_Neighborhood_embedIntoPow_comp_head_le
import Theorems.hex_4d.hex_5d.Thm_Scott1980_Neighborhood_trianglelefteq_of_projectionPair


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise511
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood
theorem _root_.solution : V ⊴ iterSys V :=
  trianglelefteq_of_projectionPair (embedIntoPow V) (head V)
    (head_comp_embedIntoPow V) (embedIntoPow_comp_head_le V)
end Scott1980.Neighborhood
