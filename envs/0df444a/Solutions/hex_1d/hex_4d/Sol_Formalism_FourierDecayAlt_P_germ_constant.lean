-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.germ_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:53:25.962156+00:00
-- url     : https://prove2.me/submissions/20b61f5e-534d-4172-9135-a7579c0a0a18

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Theorems.hex_30.hex_a2.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_germConst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.FormNormSumIdentities.GermConst := Formalism.FourierDecayAlt.P.FormNormSumIdentities.germConst
end Formalism.FourierDecayAlt.P
