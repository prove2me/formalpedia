-- Prove2me | solution 1 for Formalism.L2.Th1.F.th0Line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T06:31:47.408924+00:00
-- url     : https://prove2.me/submissions/18665c65-d5e0-4e6d-9153-e97867389c09

import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_da.hex_2c.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_ThetaFunctionQuasiPeriodic
import Definitions.hex_75.hex_8a.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_EvenThetaSecond
import Definitions.hex_1b.hex_f2.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_MemOfDenEqZero
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Theorems.hex_72.hex_0a.Thm_Formalism_L2_Th1_F_even_theta_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
namespace Formalism.L2.Th1.F
theorem _root_.solution : ThetaZeroLine := even_theta_line
end Formalism.L2.Th1.F
