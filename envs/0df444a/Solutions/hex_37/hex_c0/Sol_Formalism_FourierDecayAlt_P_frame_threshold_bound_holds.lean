-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.frame_threshold_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:02:31.147194+00:00
-- url     : https://prove2.me/submissions/5ee215e2-66e6-45b6-98f2-28da4d1c0174

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_33.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameThresholdBoundHolds
import Theorems.hex_53.hex_76.Thm_Formalism_FourierDecayAlt_P_PBD_frame_threshold_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBD.FrameThresholdBound := Formalism.FourierDecayAlt.P.PBD.frame_threshold_bound
end Formalism.FourierDecayAlt.P
