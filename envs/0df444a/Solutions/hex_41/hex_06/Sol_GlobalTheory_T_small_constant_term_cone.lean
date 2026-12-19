-- Prove2me | solution 1 for GlobalTheory.T.small_constant_term_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:11:52.526989+00:00
-- url     : https://prove2.me/submissions/c7ad945a-976b-4043-9eaf-75cf3d5e1290

import Mathlib
import Definitions.hex_c5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallConstantTermCone
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_46.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallConstantTermConeStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e5.hex_57.Thm_GlobalTheory_ConeSmall_ctSmallCone
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
theorem _root_.solution : GlobalTheory.ThK.KP → GlobalTheory.ThK.CTSmallCone := by
  first | exact @GlobalTheory.ConeSmall.ctSmallCone | exact GlobalTheory.ConeSmall.ctSmallCone | (intros; apply GlobalTheory.ConeSmall.ctSmallCone <;> assumption)
end _root_.GlobalTheory.T
