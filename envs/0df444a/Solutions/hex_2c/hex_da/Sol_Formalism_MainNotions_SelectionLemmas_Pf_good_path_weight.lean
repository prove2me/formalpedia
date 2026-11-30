-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.good_path_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:38:34.538201+00:00
-- url     : https://prove2.me/submissions/a71c02ad-2d4f-4475-9f0b-ad615609ef91

import Definitions.hex_67.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfTopCount
import Definitions.hex_24.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroModUniformiser
import Definitions.hex_f4.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightAlt
import Theorems.hex_76.hex_f9.Thm_Formalism_MainNotions_SelectionLemmas_Pf_good_path_weight_of_top_count
import Theorems.hex_f1.hex_f2.Thm_Formalism_MainNotions_SelectionLemmas_Pf_top_count_lower_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) : GoodPathWeight 1088 :=
  good_path_weight_of_top_count D hAdm (top_count_lower_bounds 1088 (by norm_num))
end Formalism.MainNotions.SelectionLemmas.Pf
