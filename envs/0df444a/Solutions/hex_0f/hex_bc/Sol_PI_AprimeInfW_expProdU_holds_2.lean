-- Prove2me | solution 2 for PI.AprimeInfW.expProdU_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:12:35.099359+00:00
-- url     : https://prove2.me/submissions/cc168e11-93b1-4cd9-a6b5-ed337a4c3ad8

import Mathlib
import Definitions.hex_99.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensEx
import Definitions.hex_a6.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayValId
import Definitions.hex_40.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExEnd
import Theorems.hex_ce.hex_a2.Thm_PI_AprimeInfW_cayDensEx_holds
import Theorems.hex_10.hex_f9.Thm_PI_AprimeInfW_cayValId_holds
import Theorems.hex_53.hex_3e.Thm_PI_AprimeInfW_expProdU_of_hua


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfW
namespace PI.AprimeInfW
theorem _root_.solution : ExpProdU := expProdU_of_hua cayDensEx_holds cayValId_holds
end PI.AprimeInfW
