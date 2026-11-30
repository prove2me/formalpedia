-- Prove2me | solution 1 for Scott1980.Neighborhood.funSpace_self_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:17:23.020624+00:00
-- url     : https://prove2.me/submissions/03ffe822-00bd-4ebc-b0c2-af3a9200e101

import Definitions.hex_b8.hex_86.Def_Scott1980_Neighborhood_Exercise825Congr
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Theorems.hex_1c.hex_23.Thm_Scott1980_Neighborhood_prod_self_isomorphic
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans
import Theorems.hex_1b.hex_e9.Thm_Scott1980_Neighborhood_curry_isomorphic
import Theorems.hex_09.hex_7e.Thm_Scott1980_Neighborhood_funSpace_congr_left
import Theorems.hex_ae.hex_02.Thm_Scott1980_Neighborhood_funSpace_congr_right


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {V : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution (hDV : D ≅ᴰ funSpace D V) (hVV : prod V V ≅ᴰ V) :
    D ≅ᴰ funSpace D D :=
  have hDD : prod D D ≅ᴰ D := prod_self_isomorphic hDV hVV
  have step : funSpace D D ≅ᴰ D :=
    ((funSpace_congr_right hDV).trans (curry_isomorphic D D V).symm).trans
      ((funSpace_congr_left hDD).trans hDV.symm)
  step.symm
end Scott1980.Neighborhood
