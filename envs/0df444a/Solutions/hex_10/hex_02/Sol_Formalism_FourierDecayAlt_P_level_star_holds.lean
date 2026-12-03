-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.level_star_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:24:30.021992+00:00
-- url     : https://prove2.me/submissions/d11727a5-24c6-4a53-b849-63544bb65d73

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_21.hex_c3.Thm_Formalism_FourierDecayAlt_P_MAx1_levelStar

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
theorem _root_.solution : Formalism.FourierDecayAlt.MA.LevelStarD := by
  intro P D hD L hL
  have : Fact (D.Laws P.TT) := ⟨hD⟩
  exact levelStar P D L hL
end Formalism.FourierDecayAlt.P
