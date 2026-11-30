-- Prove2me | solution 1 for Formalism.MainNotions.N.JointCond_81_CD_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:36:15.630773+00:00
-- url     : https://prove2.me/submissions/a06de6a6-d10a-4885-a35a-929c300b0c91

import Definitions.hex_fe.hex_b7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_TwentyWordsLeB
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_19.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrystallineLatticeOfJumpPoints
import Theorems.hex_36.hex_89.Thm_Formalism_MainNotions_N_WordBase_toC
import Theorems.hex_0d.hex_b8.Thm_Formalism_MainNotions_N_WordBaseP_toBase
import Theorems.hex_02.hex_aa.Thm_Formalism_MainNotions_N_nLet_neZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Module
variable {D : D7}
variable (L : SizeData₂ D) (HW : HWOf D.loc) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
variable {L HW i r ρ π}
variable (L HW i r ρ π)
attribute [local instance] nLet_neZero
variable {L HW i r ρ π}
namespace Formalism.MainNotions.N
theorem _root_.solution (hO : LitGoodO) (hFont : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL (D := D) i)
    (hr : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r) (h : JointClosingConditions L HW i r ρ π) :
    LocalRepresentationCongruenceCondition L HW i r ρ π := by
  intro w hw
  refine ⟨(h w hw).1, fun Cx hG => ?_⟩
  obtain ⟨Wd, hb, hbox, hW⟩ := (h w hw).2 Cx hG
  have hB := hb.toBase hO hFont hr
  exact ⟨Wd, hB, hbox, hW.imp_right fun hd => ⟨WordBase.toC (hFont w hw Cx) hB, hd⟩⟩
end Formalism.MainNotions.N
