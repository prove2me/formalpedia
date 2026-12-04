-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.model_frame_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:45:14.89136+00:00
-- url     : https://prove2.me/submissions/043e0a7f-6f0b-4e5d-b98c-7c161100ae10

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws
import Theorems.hex_3f.hex_ac.Thm_Formalism_FourierDecayAlt_P_model_frame_algebra
import Theorems.hex_c0.hex_b5.Thm_Formalism_FourierDecayAlt_P_model_frame_analytic_of_parts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MAx1
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.ModelFrameAn :=
  model_frame_analytic_of_parts model_frame_algebra analytic_laws
end Formalism.FourierDecayAlt.P
