-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.highest_weight_dominant_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:30:32.099266+00:00
-- url     : https://prove2.me/submissions/6d60fd94-daa5-445b-a1e4-0a419c91c04e

import Definitions.hex_e1.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalRep
import Definitions.hex_20.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
import Theorems.hex_27.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_weight_dominant_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution : HighestWeightDominant := by
  intro K V _ _ _ _ _ n E hE lam v hv a b hab
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact highest_weight_dominant_pair hE hv h
end Formalism.MainNotions.G.GLWeightTheory
