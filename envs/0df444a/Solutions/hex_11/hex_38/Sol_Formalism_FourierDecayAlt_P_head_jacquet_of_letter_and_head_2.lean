-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.head_jacquet_of_letter_and_head
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:00.795811+00:00
-- url     : https://prove2.me/submissions/3cc6f5d6-5d28-479c-aef9-65269cd5c0a7

import Definitions.hex_5b.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJOf
import Definitions.hex_76.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActOneVariableSmul
import Definitions.hex_80.hex_77.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WordInd
import Definitions.hex_15.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZOnly
import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Definitions.hex_a7.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJacquetOfLetterAndHead
import Theorems.hex_54.hex_33.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_headJ_of
import Theorems.hex_1d.hex_d4.Thm_Formalism_FourierDecayAlt_P_rules_closed
import Theorems.hex_49.hex_1c.Thm_Formalism_FourierDecayAlt_P_word_induction_of_parts
import Theorems.hex_bb.hex_24.Thm_Formalism_FourierDecayAlt_P_z_only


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
theorem _root_.solution (hHL : LevelPointCoordinates.HeadLetter) (hB : LevelPointCoordinates.HeadBridge) : LevelPointCoordinates.HeadJ :=
  LevelPointCoordinates.headJ_of (word_induction_of_parts hHL z_only rules_closed) hB
end Formalism.FourierDecayAlt.P
