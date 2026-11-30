-- Prove2me | solution 1 for Formalism.MainNotions.N.WordBase.toC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:31:44.173255+00:00
-- url     : https://prove2.me/submissions/053e8614-d7fd-4ade-ba6f-0ad6e78918aa

import Definitions.hex_fe.hex_b7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_TwentyWordsLeB
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_19.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrystallineLatticeOfJumpPoints
import Theorems.hex_28.hex_29.Thm_Formalism_MainNotions_N_zeta_of_good
import Theorems.hex_62.hex_6e.Thm_Formalism_MainNotions_N_multV_nonneg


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
variable {L : SizeData₂ D} {HW : HWOf D.loc} {F : FonOf D.loc D.locA HW} {i : D.nd.Loc} {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
    {ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} {π : D.nd.X i}
    {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}
    {Cx : Formalism.MainNotions.TruncatedSeriesCountingIdentities.CoefExt D i w hw} {hG : Good (D.nbr i w hw).Kw 1 Cx.LL}
namespace Formalism.MainNotions.N
namespace WordBase
theorem _root_.solution (hF : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAt (Br.PD D.loc D.nbr i w hw) ↥Cx.LL.1 ↥(OL Cx.LL))
    {Wd : WordDat (nLet i w hw)} (hb : WordBase L HW i r ρ π w hw Cx hG Wd) : WordBaseC (HW := HW) ρ π hG Wd := by
  refine ⟨zeta_of_good (D.loc (D.nd.l i)) hG, ?_⟩
  intro T₂ h2 a τ hτ
  obtain ⟨hc2, hlow⟩ := hb.t2 T₂ h2
  have hdr : IsDR ((D.loc (D.nd.l i)).PD (D.nbr i w hw).Kw) T₂.ρ := hF.2.2.2 (GRep.ofLat T₂) hc2
  classical
  have := (D.nbr i w hw).Kw.2
  let ft : Fintype (↥(D.nbr i w hw).Kw.1 →ₐ[ℚ_[D.nd.l i]] ↥Cx.LL.1) := Fintype.ofFinite _
  refine le_trans ?_ (hlow ft a)
  unfold Formalism.MainNotions.TruncatedSeriesCountingBounds.lowCount
  exact Finset.single_le_sum
    (f := fun τ' => ∑ x ∈ Finset.Icc (-(Wd.η : ℤ)) (Wd.η : ℤ),
      multV ((D.loc (D.nd.l i)).PD (D.nbr i w hw).Kw) T₂.ρ τ' x)
    (fun τ' _ => Finset.sum_nonneg fun x _ => multV_nonneg _ _ hdr τ' x)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ⟩)
end WordBase
end Formalism.MainNotions.N
