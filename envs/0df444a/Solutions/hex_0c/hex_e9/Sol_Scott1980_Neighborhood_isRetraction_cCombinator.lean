-- Prove2me | solution 1 for Scott1980.Neighborhood.isRetraction_cCombinator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:15:09.763727+00:00
-- url     : https://prove2.me/submissions/645dd86b-9209-49db-93f4-e80e4a5631db

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_43.hex_c8.Thm_Scott1980_Neighborhood_ApproximableMap_comp_assoc
import Theorems.hex_a3.hex_14.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution : IsRetraction cCombinator := by
  show (cInj.comp cProj).comp (cInj.comp cProj) = cInj.comp cProj
  rw [comp_assoc, ← comp_assoc cProj cInj cProj, cProj_comp_cInj, idMap_comp]
end Scott1980.Neighborhood
