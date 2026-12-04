-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ProductExactness.StepReal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:14:43.242266+00:00
-- url     : https://prove2.me/submissions/c3e95d21-5d06-49d5-b03d-bfb8e35a7295

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_89.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepRealHolds
import Theorems.hex_a0.hex_97.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_stepReal_of_witt
import Theorems.hex_d9.hex_59.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_witt_of_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
theorem _root_.solution : StepReal :=
  stepReal_of_witt (fun _ _ ε x y hG hnd => Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.witt_of_gram ε x y hG hnd)
end Formalism.L2.SG.RealObj.InfCut.ProductExactness
