-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.lemT_of_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:21:55.515728+00:00
-- url     : https://prove2.me/submissions/e8723f72-c2ab-48a3-a441-e3fe65c154ba

import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
import Definitions.hex_48.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ProdFromSelfEqOne
import Definitions.hex_77.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypOfTypical
import Definitions.hex_67.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfTopCount
import Theorems.hex_2b.hex_a8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_atypical_path_small_weight
import Theorems.hex_66.hex_64.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_lemT_of
import Theorems.hex_8d.hex_b1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_path_count_finite
import Theorems.hex_1e.hex_b7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_path_weight_eq_rank
import Theorems.hex_29.hex_5b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_T_typical_path_orders_small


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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf.T
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) : LemT :=
  lemT_of (path_weight_eq_rank D hAdm.2.2.1 hAdm.2.2.2.1 hAdm.2.2.2.2.1) path_count_finite (atypical_path_small_weight D hAdm.2.2.1) typical_path_orders_small
end Formalism.MainNotions.SelectionLemmas.Pf
