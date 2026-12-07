-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.modelPlaceBuilt2_of_chartEqs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:41:22.159806+00:00
-- url     : https://prove2.me/submissions/3a65f73d-174d-4cef-831e-649581db0476

import Definitions.hex_d6.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfPublished
import Definitions.hex_b2.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEllRegW
import Definitions.hex_a1.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelPlaceBuilt2OfChartEqs
import Theorems.hex_c4.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutMP_jfSmoothBuilt_of_chartEqs
import Theorems.hex_22.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutMP_modelPlaceBuilt2_of_jf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (hE : SmoothTransferRegularity.ChartEqs) : Formalism.FourierDecayAlt.JCT.ModelPlaceBuilt2 :=
  modelPlaceBuilt2_of_jf (jfSmoothBuilt_of_chartEqs hE)
end Formalism.FourierDecayAlt.P.CutMP
