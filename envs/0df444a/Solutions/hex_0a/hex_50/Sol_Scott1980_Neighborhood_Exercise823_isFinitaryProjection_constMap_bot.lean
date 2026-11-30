-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise823.isFinitaryProjection_constMap_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:28:40.04767+00:00
-- url     : https://prove2.me/submissions/bdc9db3e-da23-4a92-8438-1423e5bbaa5c

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Theorems.hex_69.hex_2b.Thm_Scott1980_Neighborhood_Exercise823_isProjection_constMap_bot

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise823
theorem _root_.solution (E : NeighborhoodSystem α) :
    IsFinitaryProjection (constMap E E.bot) :=
  ⟨isProjection_constMap_bot E, Unit, unitSys, ⟨finitaryWitnessEquivBot E⟩⟩
end Scott1980.Neighborhood.Exercise823
