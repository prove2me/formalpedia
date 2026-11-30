-- Prove2me | solution 1 for Formalism.L2.Th1.E.analytic_point_map_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:11.90313+00:00
-- url     : https://prove2.me/submissions/d1093f62-aaec-4e55-ba64-5d0a972043a4

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_a9.hex_77.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Classical
namespace Formalism.L2.Th1.E
theorem _root_.solution : PtWAdd := by
  intro l _ L ι W hU s t
  exact AnaSysW.ptW_add hU s t
end Formalism.L2.Th1.E
