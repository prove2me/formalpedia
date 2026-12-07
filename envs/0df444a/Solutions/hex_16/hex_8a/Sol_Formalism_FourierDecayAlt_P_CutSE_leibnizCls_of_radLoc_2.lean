-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutSE.leibnizCls_of_radLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:49:58.26148+00:00
-- url     : https://prove2.me/submissions/41812313-936c-45ae-8bf8-c88552a9cfda

import Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
import Definitions.hex_25.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralSobolevSecondOrder
import Definitions.hex_5b.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSMeas
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
import Definitions.hex_fc.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JslHsInnerSelfNorm
import Definitions.hex_4c.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeibnizClsC
import Definitions.hex_9e.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceDone
import Theorems.hex_06.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutSE_jSliceGenC_of_radLoc
import Theorems.hex_2b.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutSE_leibnizCls_of_jSliceC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hR : JSRadLoc) : LeibnizCls :=
  leibnizCls_of_jSliceC (jSliceGenC_of_radLoc hR)
end Formalism.FourierDecayAlt.P.CutSE
