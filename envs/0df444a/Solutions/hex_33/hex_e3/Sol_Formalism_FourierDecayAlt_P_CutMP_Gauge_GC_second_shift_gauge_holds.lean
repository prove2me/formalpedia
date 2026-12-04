-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.second_shift_gauge_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:52:15.444474+00:00
-- url     : https://prove2.me/submissions/032f4c30-eeea-4858-9f40-e27978c2c776

import Definitions.hex_63.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLocal
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_12.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSPhase
import Definitions.hex_79.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadT
import Definitions.hex_63.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdj
import Definitions.hex_3f.hex_21.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTSS
import Theorems.hex_c4.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTSS_of_adj
import Theorems.hex_97.hex_70.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_second_shift_adjoint_pointwise


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTSS := gTSS_of_adj second_shift_adjoint_pointwise
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
