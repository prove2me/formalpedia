-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_level_one_word_estimate__2750e6938277
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:17:36.825258+00:00
-- url     : https://prove2.me/submissions/b7474e66-d211-44f0-8d0a-23e9ba9ccea0

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_bb.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramProductIdentities
import Definitions.hex_21.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelOneWordEstimate
import Theorems.hex_57.hex_fc.Thm_Formalism_FourierDecayAlt_P_PBD_level_one_word_estimate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBD.LevelOneWordEstimate := Formalism.FourierDecayAlt.P.PBD.level_one_word_estimate
end Formalism.FourierDecayAlt.P
