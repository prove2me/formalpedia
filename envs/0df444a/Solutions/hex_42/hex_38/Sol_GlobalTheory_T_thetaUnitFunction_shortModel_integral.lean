-- Prove2me | solution 1 for GlobalTheory.T.thetaUnitFunction_shortModel_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:47:38.050326+00:00
-- url     : https://prove2.me/submissions/188ff073-709b-429f-9385-104076154c5c

import Mathlib
import Definitions.hex_8b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaUnitFunctionShortModelIntegral
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaUnitFunctionShortModelIntegralStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_2b.hex_97.Thm_GlobalTheory_ShortModelTheta_thetaTie_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.L2.KerInert.BeCob.ThetaTie := by
  first | exact @GlobalTheory.ShortModelTheta.thetaTie_holds | exact GlobalTheory.ShortModelTheta.thetaTie_holds | (intros; apply GlobalTheory.ShortModelTheta.thetaTie_holds <;> assumption)
end _root_.GlobalTheory.T
