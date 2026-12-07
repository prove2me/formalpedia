-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.thmPActualCpt_of_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:03:06.038663+00:00
-- url     : https://prove2.me/submissions/369037dd-3bb5-41c9-83a0-6e83ac51cf82

import Definitions.hex_43.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopHer
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Definitions.hex_9e.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceDone
import Definitions.hex_c2.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSRadLoc
import Definitions.hex_5c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfSpectralData
import Definitions.hex_b3.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE_TopSpec
import Theorems.hex_36.hex_3b.Thm_Formalism_FourierDecayAlt_P_CutSE_leibniz_class
import Theorems.hex_aa.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutSE_density_smooth_class
import Theorems.hex_a2.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutSE_one_letter_density_estimate
import Theorems.hex_a5.hex_32.Thm_Formalism_FourierDecayAlt_P_CutSE_radDecay_of_spec
import Theorems.hex_9f.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutSE_thmPActualCpt_of_leaves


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
theorem _root_.solution (h : RDIdentSpec) : Formalism.FourierDecayAlt.P5.ThmPActualCpt :=
  thmPActualCpt_of_leaves (one_letter_density_estimate leibniz_class density_smooth_class) density_smooth_class
    (radDecay_of_spec h)
end Formalism.FourierDecayAlt.P.CutSE
