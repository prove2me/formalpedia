-- Prove2me | solution 1 for Scott1980.Neighborhood.example84b_smash
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:09:09.749595+00:00
-- url     : https://prove2.me/submissions/f0e7cdc5-add2-42ae-8ece-6d16464d33a5

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
import Theorems.hex_de.hex_73.Thm_Scott1980_Neighborhood_smashRetraction_eq_retractionOfSubsystem
import Theorems.hex_e4.hex_81.Thm_Scott1980_Neighborhood_Subsystem_isProjection_retractionOfSubsystem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution :
    IsProjection (smashRetraction (D := D) (E := E)) ∧
      Nonempty ((Exercise510.smash D E).Element ≃o
        {z : (prod D E).Element // smashRetraction.toElementMap z = z}) := by
  rw [smashRetraction_eq_retractionOfSubsystem]
  exact ⟨Subsystem.isProjection_retractionOfSubsystem smash_subsystem_prod,
    ⟨Subsystem.elementIso smash_subsystem_prod⟩⟩
end Scott1980.Neighborhood
