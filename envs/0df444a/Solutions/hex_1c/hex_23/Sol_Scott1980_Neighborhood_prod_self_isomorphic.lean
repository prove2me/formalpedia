-- Prove2me | solution 1 for Scott1980.Neighborhood.prod_self_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:14:25.829427+00:00
-- url     : https://prove2.me/submissions/10a21da5-b315-46f4-807e-6493828420e5

import Definitions.hex_b8.hex_86.Def_Scott1980_Neighborhood_Exercise825Congr
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans
import Theorems.hex_26.hex_e8.Thm_Scott1980_Neighborhood_funProd_isomorphic
import Theorems.hex_ae.hex_02.Thm_Scott1980_Neighborhood_funSpace_congr_right


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {V : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution (hDV : D ≅ᴰ funSpace D V) (hVV : prod V V ≅ᴰ V) :
    prod D D ≅ᴰ D :=
  ((hDV.prod hDV).trans (funProd_isomorphic).symm).trans
    ((funSpace_congr_right hVV).trans hDV.symm)
end Scott1980.Neighborhood
