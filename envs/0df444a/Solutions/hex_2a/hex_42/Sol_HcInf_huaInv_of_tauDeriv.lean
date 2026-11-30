-- Prove2me | solution 1 for HcInf.huaInv_of_tauDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:07:13.918975+00:00
-- url     : https://prove2.me/submissions/bc450b81-589a-4dac-b42a-0df903de0153

import Definitions.hex_8b.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExHua
import Definitions.hex_3e.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_HuaInvOfTauDeriv
import Theorems.hex_bd.hex_59.Thm_HcInf_det_ayb
import Theorems.hex_28.hex_0f.Thm_HcInf_huaInv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HcInf
open HcS.BasicNotions Matrix
namespace HcInf
theorem _root_.solution (h2 : TauDeriv) : HuaInv := huaInv_of det_ayb h2
end HcInf
