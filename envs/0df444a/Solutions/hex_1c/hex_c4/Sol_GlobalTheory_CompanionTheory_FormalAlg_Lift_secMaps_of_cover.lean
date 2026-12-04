-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.secMaps_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:16:21.97912+00:00
-- url     : https://prove2.me/submissions/64ae7f2e-6836-4b87-8912-6bdba5381d97

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_33.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpensStatement
import Definitions.hex_d4.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftProjectiveEmbeddingCompatible
import Theorems.hex_9a.hex_08.Thm_GlobalTheory_AbLaw_SecOn_coord_congr
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X X' : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {A B : LB X} (hA : A.IsLB) (hB : B.IsLB) (w : LB.Iso A B) (hw : w.IsGen)
    {κ : Type} (O : κ → X.Opens) (hO : ⨆ a, O a = ⊤) (s : LB.Sec A) (t : LB.Sec B)
    (h : ∀ a, SecOn.congr hA hB w hw (O a) (GlobalTheory.LB.ofSec s (O a)) = GlobalTheory.LB.ofSec t (O a)) :
    SecMaps w s t := by
  rintro ⟨p, q⟩
  refine ext_germ fun x hx => ?_
  obtain ⟨a, ha⟩ : ∃ a, x ∈ O a := by
    have hx' : x ∈ (⨆ a, O a) := by rw [hO]; trivial
    exact TopologicalSpace.Opens.mem_iSup.1 hx'
  have hp : O a ⊓ (B.U p ⊓ A.U q) ≤ O a ⊓ B.U p := inf_le_inf_left _ inf_le_left
  have hq : O a ⊓ (B.U p ⊓ A.U q) ≤ O a ⊓ A.U q := inf_le_inf_left _ inf_le_right
  have hh : O a ⊓ (B.U p ⊓ A.U q) ≤ B.U p ⊓ A.U q := inf_le_right
  have e := SecOn.coord_congr hA hB w hw (GlobalTheory.LB.ofSec s (O a)) p q hp hq hh
  rw [h a, GlobalTheory.LB.coord_ofSec, GlobalTheory.LB.coord_ofSec] at e
  have hxW : x ∈ O a ⊓ (B.U p ⊓ A.U q) := ⟨ha, hx⟩
  change resG X hp (resG X _ (t.f p)) = resG X hh _ * resG X hq (resG X _ (s.f q)) at e
  rw [resG_resG, resG_resG] at e
  refine (germ_resG hh x hxW _).symm.trans ((congrArg _ ?_).trans (germ_resG hh x hxW _))
  rw [map_mul, resG_resG, resG_resG]
  exact e
end GlobalTheory.CompanionTheory.FormalAlg.Lift
