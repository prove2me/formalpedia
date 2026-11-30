-- Prove2me | solution 1 for Formalism.ExponentWindows.E.splitting_of_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:37:11.984951+00:00
-- url     : https://prove2.me/submissions/740e4e07-1e90-41e8-b3a1-81c4151adee9

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_f7.hex_b2.Thm_Formalism_ExponentWindows_E_S1_splitting_of_positive_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
namespace Formalism.ExponentWindows.E
theorem _root_.solution : Step1 := S1.splitting_of_positive_level
end Formalism.ExponentWindows.E
