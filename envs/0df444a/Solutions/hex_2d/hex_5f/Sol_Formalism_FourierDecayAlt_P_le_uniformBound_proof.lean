-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.le_uniformBound_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T16:48:21.243692+00:00
-- url     : https://prove2.me/submissions/aeab223e-3a9f-47d7-8d55-d1473324c9ce

import Definitions.hex_67.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightedL2ConstMul
import Definitions.hex_61.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cauchy
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Theorems.hex_21.hex_fe.Thm_Formalism_FourierDecayAlt_P_LEx1_uniformBound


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
theorem _root_.solution : Formalism.FourierDecayAlt.LE.UniformBound := Formalism.FourierDecayAlt.P.LEx1.uniformBound
end Formalism.FourierDecayAlt.P
