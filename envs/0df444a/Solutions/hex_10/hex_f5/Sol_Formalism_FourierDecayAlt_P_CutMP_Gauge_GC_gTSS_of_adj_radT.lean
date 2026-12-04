-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gTSS_of_adj_radT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:36:56.353531+00:00
-- url     : https://prove2.me/submissions/92c17620-0b1a-47a0-9fcf-611874220279

import Definitions.hex_63.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSLocal
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_12.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSPhase
import Definitions.hex_79.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCLRadT
import Definitions.hex_63.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdj
import Definitions.hex_3f.hex_21.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTSS
import Theorems.hex_bd.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSC_second_shift_constant
import Theorems.hex_e8.hex_e1.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSPh_second_shift_phase_holds
import Theorems.hex_6e.hex_66.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTSSLocal_of_radT
import Theorems.hex_3f.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_gTSS_of_cut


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
theorem _root_.solution : GTSSAdjPt → GTCLRadT → GTSS := fun hA hR =>
  gTSS_of_cut (gTSSLocal_of_radT hR) hA SSC.second_shift_constant SSPh.second_shift_phase_holds
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
