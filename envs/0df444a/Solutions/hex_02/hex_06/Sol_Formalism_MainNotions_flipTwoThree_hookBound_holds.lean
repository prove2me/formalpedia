-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.hookBound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:14:42.992319+00:00
-- url     : https://prove2.me/submissions/26bae615-527b-4c7f-ae75-71c67b5dec5c

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_69.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StdSlopeLow
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Theorems.hex_04.hex_ab.Thm_hook_length_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution : HookBound := hook_length_bound
end Formalism.MainNotions.flipTwoThree
