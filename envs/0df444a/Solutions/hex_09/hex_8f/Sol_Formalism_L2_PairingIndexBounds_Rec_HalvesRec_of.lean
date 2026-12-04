-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.HalvesRec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:28:07.94275+00:00
-- url     : https://prove2.me/submissions/c493edd6-d01c-48e3-af88-c352eacf2a68

import Definitions.hex_38.hex_70.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_Assemble
import Definitions.hex_96.hex_7e.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_ClosureCharacterHolds
import Definitions.hex_76.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_ModelXiAll
import Definitions.hex_f8.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_ModelXiOfParts
import Theorems.hex_70.hex_63.Thm_Formalism_L2_PairingIndexBounds_Rec_closure_character_holds
import Theorems.hex_e7.hex_dc.Thm_Formalism_L2_PairingIndexBounds_Rec_halvesRec_of_clos
import Theorems.hex_0a.hex_90.Thm_Formalism_L2_PairingIndexBounds_Rec_low_approximation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (hA : HfIntRec) (hB : SelfDualRec) : HalvesRec :=
  halvesRec_of_clos closure_character_holds low_approximation_holds hA hB
end Formalism.L2.PairingIndexBounds.Rec
