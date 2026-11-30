-- Prove2me | solution 2 for Scott1980.Neighborhood.isFinitaryProjection_piU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:08:55.222977+00:00
-- url     : https://prove2.me/submissions/fb858602-d070-4c80-8d51-56e370d5e02a

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_5b.hex_e4.Thm_Scott1980_Neighborhood_isProjection_piU
import Theorems.hex_15.hex_97.Thm_Scott1980_Neighborhood_isFinitary_piU_of_isFinitary_piD
import Theorems.hex_61.hex_b0.Thm_Scott1980_Neighborhood_isFinitaryProjection_piD

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d : ApproximableMap U U) : IsFinitaryProjection (piU d) :=
  ⟨isProjection_piU d, isFinitary_piU_of_isFinitary_piD (isFinitaryProjection_piD d).2⟩
end Scott1980.Neighborhood
