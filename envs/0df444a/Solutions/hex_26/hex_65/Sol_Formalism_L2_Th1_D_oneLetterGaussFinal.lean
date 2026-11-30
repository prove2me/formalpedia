-- Prove2me | solution 1 for Formalism.L2.Th1.D.oneLetterGaussFinal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:43:32.428189+00:00
-- url     : https://prove2.me/submissions/34a380da-2656-430f-90be-9336f5ac1734

import Definitions.hex_35.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_FinalOfNRDense
import Definitions.hex_86.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_OneLetterGaussEveryOf
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Theorems.hex_31.hex_2e.Thm_Formalism_L2_Th1_D_nrcmOfCM4
import Theorems.hex_ff.hex_9f.Thm_P2M_Formalism_L2_Th1_D_OneLetterGaussFinal_of__6fa4d5a5c8bd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
namespace Formalism.L2.Th1.D
theorem _root_.solution : OneLetterGaussFinal := OneLetterGaussFinal_of' nrcmOfCM4
end Formalism.L2.Th1.D
