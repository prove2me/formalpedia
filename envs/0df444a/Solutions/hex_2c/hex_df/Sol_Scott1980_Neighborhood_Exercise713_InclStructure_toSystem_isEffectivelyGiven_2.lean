-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise713.InclStructure.toSystem_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:13:24.360145+00:00
-- url     : https://prove2.me/submissions/849b89ee-13df-4259-815b-15949074a82a

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)
theorem _root_.solution : I.toSystem.IsEffectivelyGiven  := by
  exact ⟨I.toPresentation⟩

