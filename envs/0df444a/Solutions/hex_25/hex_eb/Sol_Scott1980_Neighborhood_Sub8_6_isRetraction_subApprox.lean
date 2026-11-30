-- Prove2me | solution 1 for Scott1980.Neighborhood.Sub8_6.isRetraction_subApprox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:37.890538+00:00
-- url     : https://prove2.me/submissions/47b6028b-8d4f-46e0-9b48-d588f695d4d3

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Theorems.hex_01.hex_b1.Thm_Scott1980_Neighborhood_Sub8_6_toElementMap_subApprox_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Sub8_6
namespace Scott1980.Neighborhood.Sub8_6
theorem _root_.solution : IsRetraction (subApprox (E := E)) :=
  le_antisymm (le_iff_toElementMap_le.mpr fun φ => (toElementMap_subApprox_comp φ).le)
    (le_iff_toElementMap_le.mpr fun φ => (toElementMap_subApprox_comp φ).ge)
end Scott1980.Neighborhood.Sub8_6
