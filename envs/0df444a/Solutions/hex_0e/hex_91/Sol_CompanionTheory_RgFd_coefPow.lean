-- Prove2me | solution 1 for CompanionTheory.RgFd.coefPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:50:33.313391+00:00
-- url     : https://prove2.me/submissions/a0546b35-1e2d-4b31-a65a-b612d840d753

import Definitions.hex_37.hex_f1.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CkModel
import Definitions.hex_7b.hex_f2.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CkTwist
import Definitions.hex_38.hex_60.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_FormalDegreeFormula_CoefPow
import Theorems.hex_05.hex_5b.Thm_CompanionTheory_RgFd_CkM_ckModel
import Theorems.hex_e7.hex_4e.Thm_CompanionTheory_RgFd_ckTwist
import Theorems.hex_95.hex_6c.Thm_CompanionTheory_RgFd_coefPow_of
import Theorems.hex_94.hex_b4.Thm_CompanionTheory_RgFd_model_functions_multiply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgFd
namespace CompanionTheory.RgFd
theorem _root_.solution : CoefPow := coefPow_of CkM.ckModel ckTwist model_functions_multiply
end CompanionTheory.RgFd
