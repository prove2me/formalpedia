-- Prove2me | solution 1 for UpperTheory.V.Cu.TorusWeightSpan.wt_mth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:31.835483+00:00
-- url     : https://prove2.me/submissions/16184df0-fdb4-4f58-825e-543baa5eaa81

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_76.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PTorusY

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.TorusWeightSpan
namespace UpperTheory.V.Cu.TorusWeightSpan
theorem _root_.solution : ∀ i j : Fin 4, wt i j = -wTh → i = 3 ∧ j = 0 := by decide
end UpperTheory.V.Cu.TorusWeightSpan
