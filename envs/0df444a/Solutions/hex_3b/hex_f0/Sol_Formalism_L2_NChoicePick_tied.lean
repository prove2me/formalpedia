-- Prove2me | solution 1 for Formalism.L2.NChoicePick.tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:38:20.071594+00:00
-- url     : https://prove2.me/submissions/90b6967c-e810-4032-92e1-ff80e52ddc65

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_2f.hex_d7.Thm_Formalism_L2_expPick_good
import Theorems.hex_1a.hex_35.Thm_Formalism_L2_one_of_pack_eq
import Theorems.hex_e7.hex_5c.Thm_Formalism_L2_NChoicePick_pick_eq
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good
import Theorems.hex_b1.hex_af.Thm_Formalism_MainNotions_TwConjAt_twI_conj
import Theorems.hex_b2.hex_9c.Thm_Formalism_MainNotions_TwGoodAll_one
import Theorems.hex_8b.hex_aa.Thm_Formalism_MainNotions_twistedAt_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
namespace Formalism.L2
namespace NChoicePick
theorem _root_.solution (hT : NChoicePick D C I Av) : NChoiceTied D C I Av where
  twI_conj := hT.twI_conj
  sd_place w _ := hT.sd_place w
  emb_side w _ := hT.emb_side w
  sd_conj w _ := hT.sd_conj w
  one w w' hw hw' h := one_of_pack_eq _ (by rw [hT.pick w' hw', hT.pick w hw, h])
  good w hw hE := by
    have hG := expPick_good D I (avD D Av (C.twI w)) (C.twI w) hE
    rw [← hT.pick_eq w hw] at hG
    exact hG
  conj w hw := by rw [hT.pick _ ((twistedAt_conj D w).2 hw), hT.pick w hw, hT.twI_conj w]
end NChoicePick
end Formalism.L2
