-- Prove2me | solution 1 for Formalism.MainNotions.N.WordBaseP.toBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:56:14.115074+00:00
-- url     : https://prove2.me/submissions/37247330-6242-4d68-a523-994e24db1eb3

import Definitions.hex_fe.hex_b7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_TwentyWordsLeB
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_19.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrystallineLatticeOfJumpPoints
import Theorems.hex_1a.hex_b4.Thm_Formalism_MainNotions_N_crystalline_lattice_of_jump_points
import Theorems.hex_73.hex_3a.Thm_Formalism_MainNotions_N_rDuO_cont
import Theorems.hex_24.hex_9c.Thm_Formalism_MainNotions_N_locC_cont
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split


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
namespace Formalism.MainNotions.N
namespace WordBaseP
theorem _root_.solution (hO : LitGoodO) (hFont : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL (D := D) i)
    (hr : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r)
    {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}
    {Cx : Formalism.MainNotions.TruncatedSeriesCountingIdentities.CoefExt D i w hw} {hG : Good (D.nbr i w hw).Kw 1 Cx.LL}
    {Wd : WordDat (nLet i w hw)} (h : WordBaseP L HW i r ρ π w hw Cx hG Wd) :
    WordBase L HW i r ρ π w hw Cx hG Wd where
  unram := h.unram
  deg := h.deg
  split := h.split
  dvr := (hO (D.nd.l i) Cx.LL).1
  t1 := crystalline_lattice_of_jump_points (hFont w hw Cx) (fun x v => locC_cont D i _ (rDuO_cont i r hr x) w hw Cx v) h.pts
  t2 := h.t2
  thick_or := h.thick_or
  h_le := h.h_le
  w_le := h.w_le
  S_le := h.S_le
  η_le := h.η_le
  m_eq := h.m_eq
end WordBaseP
end Formalism.MainNotions.N
