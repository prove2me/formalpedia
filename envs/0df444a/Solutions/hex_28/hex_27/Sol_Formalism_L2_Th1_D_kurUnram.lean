-- Prove2me | solution 1 for Formalism.L2.Th1.D.kurUnram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:47:33.38569+00:00
-- url     : https://prove2.me/submissions/8172ef02-eda1-4d23-b58e-6d45e6f6cea2

import Definitions.hex_2e.hex_59.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TransportFirstLevel
import Definitions.hex_fc.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExistsUnitFactorizationBounded
import Definitions.hex_c6.hex_29.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_IntegralPartAtVariable
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Theorems.hex_2e.hex_57.Thm_Formalism_L2_Th1_D_kurIntegers
import Theorems.hex_bf.hex_f1.Thm_Formalism_L2_Th1_D_KurUnram_of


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
theorem _root_.solution : KurUnram := KurUnram_of kurIntegers
end Formalism.L2.Th1.D
