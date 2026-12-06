-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutSE.jSliceGenC_of_radLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:45:41.076829+00:00
-- url     : https://prove2.me/submissions/1d5e3fc3-e1ca-4ce0-949d-2c15d471ac49

import Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
import Definitions.hex_25.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralSobolevSecondOrder
import Definitions.hex_5b.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSMeas
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
import Definitions.hex_fc.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JslHsInnerSelfNorm
import Definitions.hex_4c.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSELeibnizClsC
import Definitions.hex_9e.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceDone
import Theorems.hex_8e.hex_db.Thm_Formalism_FourierDecayAlt_P_CutSE_jSL2Loc_of
import Theorems.hex_70.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutSE_jSliceGenC_of_sob2_meas_locality
import Theorems.hex_91.hex_02.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_measurability
import Theorems.hex_b9.hex_22.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_sobolev_second_order
import Theorems.hex_6e.hex_65.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_word_normal_form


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
theorem _root_.solution (hR : JSRadLoc) : JSliceGenC :=
  jSliceGenC_of_sob2_meas_locality spectral_sobolev_second_order spectral_measurability (jSL2Loc_of spectral_word_normal_form hR)
end Formalism.FourierDecayAlt.P.CutSE
