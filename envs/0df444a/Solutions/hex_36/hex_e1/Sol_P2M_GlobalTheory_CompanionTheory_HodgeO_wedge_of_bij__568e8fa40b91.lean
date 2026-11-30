-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_HodgeO_wedge_of_bij__568e8fa40b91
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:57:24.520405+00:00
-- url     : https://prove2.me/submissions/15782760-6aab-49a7-9842-a2810a5ce97b

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e2.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeTransport
import Theorems.hex_34.hex_ff.Thm_GlobalTheory_CompanionTheory_HodgeO_wedge_transport
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyTwo_cup
import Theorems.hex_fc.hex_00.Thm_GlobalTheory_CechDR_IsPull1_cup
import Theorems.hex_46.hex_f2.Thm_GlobalTheory_Cris_IsMor_pullCohomologyTwo_cup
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgeO
variable {R : Type} [CommRing R]
variable {C C' : Type} [Category.{0} C] [Category.{0} C'] {F : C ⥤ CommAlgCat.{0} R}
  {F' : C' ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.HodgeO
theorem _root_.solution (m : CoefMap (RingHom.id R) F F') (h₁ : Function.Bijective m.pull1)
    (h₂ : Function.Bijective m.pull2) (h : Wedge F') : Wedge F :=
  wedge_transport (LinearEquiv.ofBijective m.pull1 h₁).symm (LinearEquiv.ofBijective m.pull2 h₂).symm
    (fun a b ↦ cup F' a b) (fun a b ↦ cup F a b) (fun a b ↦ by
      refine (LinearEquiv.symm_apply_eq _).2 ?_
      refine Eq.trans ?_ (m.pullCohomologyTwo_cup _ _).symm
      change _ = cup F' (LinearEquiv.ofBijective m.pull1 h₁ _) (LinearEquiv.ofBijective m.pull1 h₁ _)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]) h
end GlobalTheory.CompanionTheory.HodgeO
