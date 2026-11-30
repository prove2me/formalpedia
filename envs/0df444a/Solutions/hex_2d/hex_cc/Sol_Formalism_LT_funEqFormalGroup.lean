-- Prove2me | solution 1 for Formalism.LT.funEqFormalGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T01:21:02.710053+00:00
-- url     : https://prove2.me/submissions/9c462959-064c-4bb2-9f48-cc72827af0ec

import Definitions.hex_09.hex_ae.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_SolveExistsProof
import Definitions.hex_34.hex_3e.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_InvInt
import Definitions.hex_cf.hex_18.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_SigmaNormLeOne
import Definitions.hex_d6.hex_77.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MemSpanOfNormLe
import Definitions.hex_40.hex_18.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_NormSigmaLeOne
import Definitions.hex_03.hex_92.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MapSubtypeInjective
import Definitions.hex_2e.hex_0c.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_CoeffSubstAddCMulXPow
import Definitions.hex_31.hex_08.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_IsHomOfSubstEqSmul
import Definitions.hex_e5.hex_7e.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_TorsionNormIterProof
import Definitions.hex_a6.hex_7b.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_NormNatCastOfNotDvd
import Definitions.hex_ad.hex_2e.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_LTLemma
import Definitions.hex_2d.hex_e8.Def_Formalism_TorsionNormIteration_LubinTateExample
import Theorems.hex_aa.hex_64.Thm_Formalism_LT_funEqGroup
import Theorems.hex_c8.hex_70.Thm_Formalism_LT_FunEqFormalGroup_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LT
universe u v
namespace Formalism.LT
theorem _root_.solution : Formalism.G.FunEqFormalGroup.{u} := FunEqFormalGroup_of funEqGroup
end Formalism.LT
