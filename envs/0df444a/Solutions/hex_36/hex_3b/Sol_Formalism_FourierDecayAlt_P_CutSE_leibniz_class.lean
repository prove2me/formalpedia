-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.leibniz_class
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:00:38.623065+00:00
-- url     : https://prove2.me/submissions/0d647992-2957-400f-8cf8-6bd6996a8eb4

import Definitions.hex_43.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopHer
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Definitions.hex_9e.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceDone
import Definitions.hex_c2.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSRadLoc
import Definitions.hex_5c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfSpectralData
import Definitions.hex_b3.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE_TopSpec
import Theorems.hex_16.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutSE_leibnizCls_of_radLoc
import Theorems.hex_29.hex_4e.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_radial_locality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
theorem solution : LeibnizCls := by
  exact leibnizCls_of_radLoc spectral_radial_locality
