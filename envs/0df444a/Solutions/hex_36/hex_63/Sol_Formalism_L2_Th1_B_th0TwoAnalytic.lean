-- Prove2me | solution 1 for Formalism.L2.Th1.B.th0TwoAnalytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:49.416906+00:00
-- url     : https://prove2.me/submissions/4069ceae-236d-4364-a404-3c96941bf559

import Definitions.hex_b7.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalI
import Definitions.hex_9a.hex_49.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_FibreIntegerInstanceHolds
import Definitions.hex_01.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormXLeOneOfNotInKernel
import Definitions.hex_1a.hex_ac.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_Th0TwoAnalyticOf
import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Theorems.hex_e9.hex_f2.Thm_Formalism_L2_Th1_B_halfFibreExists
import Theorems.hex_92.hex_5c.Thm_Formalism_L2_Th1_B_fibreZInstance
import Theorems.hex_fb.hex_6c.Thm_Formalism_L2_Th1_B_halfShiftSeries
import Theorems.hex_98.hex_6d.Thm_Formalism_L2_Th1_B_fibreMap
import Theorems.hex_00.hex_44.Thm_Formalism_L2_Th1_B_An2_Th0TwoAnalytic_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B
namespace Formalism.L2.Th1.B
theorem _root_.solution : ThetaZeroTwoAnalytic :=
  An2.Th0TwoAnalytic_of halfFibreExists fibreZInstance halfShiftSeries fibreMap
end Formalism.L2.Th1.B
