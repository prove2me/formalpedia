-- Prove2me | solution 1 for GlobalTheory.T.square_integrability
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T04:55:20.963818+00:00
-- url     : https://prove2.me/submissions/e54e5560-70b1-4336-8f3b-e63afc2a597f

import Mathlib
import Definitions.hex_77.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrability
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrabilityStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.ThK.SqInt := by
  first | exact @GlobalTheory.ThK.sqInt | exact GlobalTheory.ThK.sqInt | (intros; apply GlobalTheory.ThK.sqInt <;> assumption)
end _root_.GlobalTheory.T
