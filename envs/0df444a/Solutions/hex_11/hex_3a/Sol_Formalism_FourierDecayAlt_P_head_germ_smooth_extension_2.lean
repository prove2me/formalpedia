-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.head_germ_smooth_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:15:03.405455+00:00
-- url     : https://prove2.me/submissions/2747ea13-7326-4cff-9a11-7535237696a4

import Definitions.hex_ed.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SideOnePositive
import Definitions.hex_c1.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointLevelZeroEqEmbedding
import Definitions.hex_9b.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHBFinal
import Definitions.hex_a7.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJacquetOfLetterAndHead
import Definitions.hex_be.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFinal
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Theorems.hex_14.hex_e0.Thm_Formalism_FourierDecayAlt_P_side_one_zero
import Theorems.hex_53.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutHB_headBridge_of_rest
import Theorems.hex_57.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutHB_side_one_of_positive_and_zero
import Theorems.hex_e7.hex_40.Thm_Formalism_FourierDecayAlt_P_proper_left_variables_domain
import Theorems.hex_6b.hex_92.Thm_Formalism_FourierDecayAlt_P_side_one_positive
import Theorems.hex_d4.hex_24.Thm_Formalism_FourierDecayAlt_P_word_smooth_partial_bessel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : LevelPointCoordinates.HeadBridge :=
  CutHB.headBridge_of_rest proper_left_variables_domain word_smooth_partial_bessel
    (CutHB.side_one_of_positive_and_zero side_one_positive side_one_zero)
end Formalism.FourierDecayAlt.P
