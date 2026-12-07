-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.radial_head_of_letter_and_head
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:15.317189+00:00
-- url     : https://prove2.me/submissions/7c7621d7-f09b-4a18-a8fe-68b449aeb086

import Definitions.hex_5b.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJOf
import Definitions.hex_76.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActOneVariableSmul
import Definitions.hex_80.hex_77.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WordInd
import Definitions.hex_15.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnly
import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Definitions.hex_a7.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJacquetOfLetterAndHead
import Theorems.hex_11.hex_38.Thm_Formalism_FourierDecayAlt_P_head_jacquet_of_letter_and_head
import Theorems.hex_fe.hex_d8.Thm_Formalism_FourierDecayAlt_P_pb_radHead_of_headJ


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
theorem _root_.solution (hHL : LevelPointCoordinates.HeadLetter) (hB : LevelPointCoordinates.HeadBridge) : KB.RadHead :=
  pb_radHead_of_headJ (head_jacquet_of_letter_and_head hHL hB)
end Formalism.FourierDecayAlt.P
