-- Prove2me | solution 1 for Formalism.L2.LamCM.degree_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:53:42.607054+00:00
-- url     : https://prove2.me/submissions/bc8d35a3-d188-446d-98f2-f63bd62a2a3e

import Definitions.hex_a8.hex_e5.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_OneLeAbsNormOfLeOne
import Definitions.hex_d2.hex_3d.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_ProdMulLeDetIdeal
import Definitions.hex_61.hex_a4.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_ValuationLeOfEqAlgebraMap
import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_AbsNormSpanGalois
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CmNumbersLink
import Theorems.hex_83.hex_a4.Thm_Formalism_L2_LamCM_DegNN_of
import Theorems.hex_22.hex_34.Thm_Formalism_L2_LamCM_detLineAdmissible
import Theorems.hex_5e.hex_ed.Thm_Formalism_L2_LamCM_hadamardIdeals


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.LamCM
namespace Formalism.L2.LamCM
theorem _root_.solution : DegNN := DegNN_of hadamardIdeals detLineAdmissible
end Formalism.L2.LamCM
