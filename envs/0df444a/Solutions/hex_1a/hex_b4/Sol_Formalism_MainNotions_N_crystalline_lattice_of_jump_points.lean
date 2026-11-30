-- Prove2me | solution 1 for Formalism.MainNotions.N.crystalline_lattice_of_jump_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:26.691301+00:00
-- url     : https://prove2.me/submissions/8f2a249c-a70b-4b60-992b-21a48300770a

import Definitions.hex_fe.hex_b7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_TwentyWordsLeB
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_19.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrystallineLatticeOfJumpPoints
import Theorems.hex_c2.hex_89.Thm_Formalism_MainNotions_N_isSubquot_of_isSub
import Theorems.hex_6b.hex_ac.Thm_Formalism_MainNotions_N_subquot_crys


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
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (Cx : Formalism.MainNotions.TruncatedSeriesCountingIdentities.CoefExt D i w hw) (hG : Good (D.nbr i w hw).Kw 1 Cx.LL)
variable {HW i r w hw Cx hG}
namespace Formalism.MainNotions.N
theorem _root_.solution (hF : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAt (Br.PD D.loc D.nbr i w hw) ↥Cx.LL.1 ↥(OL Cx.LL))
    (hc : ∀ x v, Continuous fun g => (Formalism.MainNotions.TruncatedSeriesCountingIdentities.locC Cx (rDuO D.nd i r x) g).mulVec v)
    {Wd : WordDat (nLet i w hw)} (hx : JumpsPts HW i r w hw Cx hG Wd)
    (T₁ : LatW i w hw Cx) (h1 : IsSubOfTwistedDualSums i r w hw Cx T₁) :
    IsCrys ((D.loc (D.nd.l i)).PD (D.nbr i w hw).Kw) T₁.ρ ∧
    (∀ a, Formalism.MainNotions.TruncatedSeriesCountingBounds.JumpsAt (WW HW i w hw Cx hG) T₁ a (Wd.win a)) ∧
    Formalism.MainNotions.LiftingTheory.JumpsLet (WW HW i w hw Cx hG) T₁ Wd.Mi Wd.hi := by
  have key := subquot_crys (PD := Br.PD D.loc D.nbr i w hw)
    (fun x : D.nd.X i => Formalism.MainNotions.TruncatedSeriesCountingIdentities.locC Cx (rDuO D.nd i r x)) hc hF
    (S := fun τ => {z | ∀ a, Formalism.MainNotions.LiftingTheory.Over (WW HW i w hw Cx hG) τ a →
      z ∈ Wd.win a ∩ Set.Icc (-(Wd.Mi a : ℤ)) (Wd.hi a)})
    (fun x => (hx x).1) (fun x τ z hz a ha => (hx x).2 a τ ha z hz) T₁
    (isSubquot_of_isSub T₁.ρ _ h1)
  exact ⟨key.1, fun a τ hτ z hz => (key.2 τ z hz a hτ).1, fun a τ hτ z hz => (key.2 τ z hz a hτ).2⟩
end Formalism.MainNotions.N
