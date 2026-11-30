-- Prove2me | solution 1 for Scott1980.Neighborhood.gSection_piDUncurried_rel_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:19:43.582244+00:00
-- url     : https://prove2.me/submissions/81b973c5-8ab2-4814-97e7-749cfc80b6fd

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_f6.hex_2b.Thm_Scott1980_Neighborhood_toElementMap_piDUncurried
import Theorems.hex_85.hex_f7.Thm_Scott1980_Neighborhood_toElementMap_piDApply
import Theorems.hex_6e.hex_7d.Thm_Scott1980_Neighborhood_ApproximableMap_rel_iff_mem_principal


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d : ApproximableMap U U)
    {X : Set (ApproximableMap U U)} (hX : (funSpace U U).mem X) {Y Z : Set ℚ} (hY : U.mem Y) :
    (gSection (piDUncurried d) hX).rel Y Z ↔
      ((piDApply d (toApproxMap ((funSpace U U).principal hX))).toElementMap
        (U.principal hY)).mem Z := by
  rw [gSection_rel, rel_iff_mem_principal (piDUncurried d) (prod_mem_prodNbhd hX hY),
    ← pair_principal_eq_principal_prodNbhd hX hY, toElementMap_piDUncurried,
    ← toElementMap_piDApply]
end Scott1980.Neighborhood
