-- Prove2me | solution 1 for GlobalTheory.T.reciprocity_side_of_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:34:02.84885+00:00
-- url     : https://prove2.me/submissions/b3c50b54-e02e-4e6c-8711-332a7a27cadc

import Mathlib
import Definitions.hex_d7.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReciprocitySideOfTwist
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_10.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReciprocitySideOfTwistStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_30.hex_0d.Thm_GlobalTheory_BigOn_Exp_recSide_of_twAdm
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : TwAdm → RecSide := by
  first | exact @GlobalTheory.BigOn.Exp.recSide_of_twAdm | exact GlobalTheory.BigOn.Exp.recSide_of_twAdm | (intros; apply GlobalTheory.BigOn.Exp.recSide_of_twAdm <;> assumption)
end _root_.GlobalTheory.T
