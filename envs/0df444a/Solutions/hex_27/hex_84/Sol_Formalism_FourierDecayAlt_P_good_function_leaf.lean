-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.good_function_leaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:02:29.011107+00:00
-- url     : https://prove2.me/submissions/4006570e-7852-4017-83c7-777db75a21c6

import Definitions.hex_23.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFP
import Definitions.hex_4f.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GoodAlt
import Definitions.hex_29.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameParameterRegularity
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8b.hex_31.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_good_fn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : CutFP.GoodFnLeaf :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hT X j => ParameterFamilyAlgebra.good_fn hT X j
end Formalism.FourierDecayAlt.P
