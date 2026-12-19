-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.germ_data_top_levelCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T23:47:49.871251+00:00
-- url     : https://prove2.me/submissions/3ba9d158-472a-4f43-86a8-a806d6d3fbfb

import Lean
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
import Definitions.hex_c4.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptCopy
import Definitions.hex_af.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMainCpt
import Theorems.hex_6f.hex_90.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_fibreCpt
import Theorems.hex_54.hex_c9.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_germDataTopAll_of_partsCpt
import Theorems.hex_52.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_field_locality
import Theorems.hex_5c.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_field_measurability
import Theorems.hex_79.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_field_mem_unitary
import Theorems.hex_ff.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_field_supremum
import Theorems.hex_d4.hex_ef.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_Y_continuity
import Theorems.hex_68.hex_e6.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_germ_leading
import Theorems.hex_ad.hex_9a.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_gram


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
namespace _root_.Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution : GermDataTopAllCpt :=
  GT.germDataTopAll_of_partsCpt GT.top_level_gram GT.top_level_germ_leading GT.top_level_fibreCpt GT.top_level_Y_continuity
    GT.field_mem_unitary GT.field_supremum GT.field_measurability GT.field_locality
end _root_.Formalism.FourierDecayAlt.P.CutBP
end Formalism.FourierDecayAlt.P.CutBP
