-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.smooth_truncation_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:45:37.855776+00:00
-- url     : https://prove2.me/submissions/4bff00da-54e2-487b-a1d8-007225914a43

import Definitions.hex_12.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHBCutOff
import Definitions.hex_f4.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetLowW
import Definitions.hex_c8.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothTruncationInduction
import Theorems.hex_84.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutHB_truncation_off_induction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.LevelPointCoordinates.CutOffStep := by
  intro Wp Wq _ _ _ _ _ _ P p F j hj w h hh γ _ _ hγ hΩ t ht e Fc hFc hag
  exact Formalism.FourierDecayAlt.P.CutHB.truncation_off_induction Wp Wq P p F j hj w h hh γ hγ hΩ t ht e Fc hFc hag
end Formalism.FourierDecayAlt.P
