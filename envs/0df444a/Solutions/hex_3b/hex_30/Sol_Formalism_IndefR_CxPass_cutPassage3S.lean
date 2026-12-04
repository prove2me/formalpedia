-- Prove2me | solution 1 for Formalism.IndefR.CxPass.cutPassage3S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:08.682438+00:00
-- url     : https://prove2.me/submissions/58bea985-4e2e-4c4a-b3a6-3362ef781db3

import Mathlib
import Definitions.hex_89.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage3SOfSteps
import Definitions.hex_8d.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoSpec
import Definitions.hex_f4.hex_5e.Def_Formalism_LocalToGlobal_IndefiniteReal_MajorantAtBaseEqInnerOfPackage
import Definitions.hex_ec.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_RowGSurj
import Definitions.hex_89.hex_4b.Def_Formalism_LocalToGlobal_IndefiniteReal_PGoodOfRho
import Definitions.hex_ff.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage3
import Theorems.hex_2d.hex_00.Thm_Formalism_IndefR_CxPass_steps3
import Theorems.hex_4a.hex_d0.Thm_Formalism_IndefR_CxPass_cutPassage3S_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
namespace Formalism.IndefR.CxPass
theorem _root_.solution : CutPassage3S := cutPassage3S_of_steps steps3
end Formalism.IndefR.CxPass
