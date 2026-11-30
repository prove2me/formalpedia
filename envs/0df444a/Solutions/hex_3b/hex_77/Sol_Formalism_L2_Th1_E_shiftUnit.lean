-- Prove2me | solution 1 for Formalism.L2.Th1.E.shiftUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:07:17.606193+00:00
-- url     : https://prove2.me/submissions/87190058-63dc-4513-8288-d2f5f12bc261

import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_c2.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_OneLtNormXOfInKernel
import Definitions.hex_d6.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_JetsInOfOneVariable
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Theorems.hex_71.hex_78.Thm_P2M_Formalism_L2_Th1_E_shift_unit__6ad0925e1add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
namespace Formalism.L2.Th1.E
theorem _root_.solution : ShiftUnit := shift_unit'
end Formalism.L2.Th1.E
