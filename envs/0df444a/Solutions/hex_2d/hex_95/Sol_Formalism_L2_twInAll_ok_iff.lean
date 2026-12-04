-- Prove2me | solution 1 for Formalism.L2.twInAll_ok_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:50:23.456154+00:00
-- url     : https://prove2.me/submissions/34513fbb-5afa-463a-be69-946a56c29e8d

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_69.hex_17.Thm_Formalism_L2_twInOf_ok_iff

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
theorem _root_.solution (D : D7) (N0 : D.ntw.Tw → ℕ) (i : D.ntw.Tw) :
    (twInAll D N0).Ok i ↔ ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
      IntegralHeckeForms.FullRk D.nexp (IntegralHeckeForms.ExpDat.all D.nexp) i j b ((IntegralHeckeForms.ExpDat.all D.nexp).Dat0 i j b) ∧
        ∃ S, IntegralHeckeForms.BasisOf D.nexp i j b ((IntegralHeckeForms.ExpDat.all D.nexp).Dat0 i j b) S := twInOf_ok_iff D _ N0 i
end Formalism.L2
