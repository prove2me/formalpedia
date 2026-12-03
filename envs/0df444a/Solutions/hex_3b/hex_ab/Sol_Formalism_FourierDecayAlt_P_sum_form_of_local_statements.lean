-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.sum_form_of_local_statements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:21:42.128292+00:00
-- url     : https://prove2.me/submissions/e8693960-d575-44f5-9482-7499e4320ee9

import Definitions.hex_ba.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermStep
import Definitions.hex_de.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCFinal
import Theorems.hex_22.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBC_sumFormOfLoc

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
theorem _root_.solution : Formalism.FourierDecayAlt.KB.SumFormOfLoc := PBC.sumFormOfLoc
end Formalism.FourierDecayAlt.P
