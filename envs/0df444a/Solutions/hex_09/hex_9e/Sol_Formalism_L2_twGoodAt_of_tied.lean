-- Prove2me | solution 1 for Formalism.L2.twGoodAt_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:38:53.262375+00:00
-- url     : https://prove2.me/submissions/fa4d5ffd-0d66-439a-8c76-677eb680f215

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_24.hex_9f.Thm_Formalism_L2_expGood_anti
import Theorems.hex_d8.hex_15.Thm_Formalism_L2_avRec_subset_avD
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good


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
theorem _root_.solution (hT : NChoiceTied D C I Av) (hconds : Formalism.MainNotions.IntegralHeckeEveryConjugate D (BlochKatoReduction.bk0 D) I.E I.N0)
    (hW1 : ∀ w, TwistedAt D w → D.ntw.NonzeroIndexPlace (C.twI w))
    (hset : ∀ w, TwistedAt D w → BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 D) (C.twI w))
    (hI : ∀ w, TwistedAt D w → I.Ok (C.twI w)) : TwGoodAt D C I := by
  intro w hw
  exact ⟨hI w hw, expGood_anti (avRec_subset_avD D Av _)
    (hT.good w hw (And.intro hconds (And.intro (hW1 w hw) (And.intro (hset w hw) (hI w hw)))))⟩
end Formalism.L2
