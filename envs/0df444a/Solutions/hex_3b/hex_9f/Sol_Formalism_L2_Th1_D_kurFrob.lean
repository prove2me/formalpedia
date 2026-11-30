-- Prove2me | solution 1 for Formalism.L2.Th1.D.kurFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:18:03.4799+00:00
-- url     : https://prove2.me/submissions/30549f24-c96d-4a01-b8e3-2c8d12147e89

import Definitions.hex_2e.hex_59.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TransportFirstLevel
import Definitions.hex_fc.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExistsUnitFactorizationBounded
import Definitions.hex_c6.hex_29.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_IntegralPartAtVariable
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Theorems.hex_2e.hex_57.Thm_Formalism_L2_Th1_D_kurIntegers
import Theorems.hex_28.hex_27.Thm_Formalism_L2_Th1_D_kurUnram
import Theorems.hex_7e.hex_59.Thm_Formalism_L2_Th1_D_frobAIsom
import Theorems.hex_44.hex_a9.Thm_Formalism_L2_Th1_D_KurFrob_of
import Theorems.hex_e8.hex_f5.Thm_Formalism_L2_Th1_D_frobA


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
theorem _root_.solution : KurFrob := KurFrob_of frobA frobAIsom kurIntegers kurUnram
end Formalism.L2.Th1.D
