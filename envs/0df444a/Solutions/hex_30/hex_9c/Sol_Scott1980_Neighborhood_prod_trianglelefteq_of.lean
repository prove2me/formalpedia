-- Prove2me | solution 1 for Scott1980.Neighborhood.prod_trianglelefteq_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:15:49.269426+00:00
-- url     : https://prove2.me/submissions/f2b96ef3-c056-4c87-a1ee-4f4fb4592bb5

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819
import Theorems.hex_ca.hex_2b.Thm_Scott1980_Neighborhood_funSpace_dom_trianglelefteq
import Theorems.hex_af.hex_64.Thm_Scott1980_Neighborhood_prod_trianglelefteq_funSpace_TD
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_89.hex_d7.Thm_Scott1980_Neighborhood_trianglelefteq_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution (hT : TD ⊴ E) (hArrow : funSpace E E ⊴ E) :
    prod E E ⊴ E :=
  trianglelefteq_trans
    (trianglelefteq_trans prod_trianglelefteq_funSpace_TD (funSpace_dom_trianglelefteq E hT))
    hArrow
end Scott1980.Neighborhood
