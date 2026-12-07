-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.germ_data_low_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:14:56.506941+00:00
-- url     : https://prove2.me/submissions/9c5582fe-7b9f-42bd-81d8-8b414c18bdf9

import Definitions.hex_b2.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowAsm
import Definitions.hex_18.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGram
import Definitions.hex_02.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowFibre
import Definitions.hex_c2.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowCont
import Definitions.hex_f4.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGerm
import Definitions.hex_9a.hex_58.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowAll
import Theorems.hex_43.hex_db.Thm_Formalism_FourierDecayAlt_P_CutBP_germDataLowAll_of_parts
import Theorems.hex_82.hex_ee.Thm_Formalism_FourierDecayAlt_P_CutBP_low_level_continuity
import Theorems.hex_ff.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutBP_low_level_fibre
import Theorems.hex_8f.hex_92.Thm_Formalism_FourierDecayAlt_P_CutBP_low_level_germ
import Theorems.hex_ee.hex_91.Thm_Formalism_FourierDecayAlt_P_CutBP_low_level_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution : GermDataLowAll :=
  germDataLowAll_of_parts low_level_gram low_level_fibre low_level_continuity low_level_germ
end Formalism.FourierDecayAlt.P.CutBP
