-- Prove2me | solution 1 for GlobalTheory.FormVan.sec_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:40.235045+00:00
-- url     : https://prove2.me/submissions/36a7f5e6-b907-4964-8969-686c965ebfe2

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSec
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_95.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomogeneousFormSectionsEqZeroOfThickenings
import Theorems.hex_a0.hex_d4.Thm_GlobalTheory_FormVan_gs_zero
import Theorems.hex_05.hex_3d.Thm_GlobalTheory_FormVan_sval_zeroSec
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_FormVan_exists_pull_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero
import Theorems.hex_15.hex_46.Thm_GlobalTheory_SecAlg_existsUnique_sec
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FormVan
variable {X X' Z : Scheme.{0}}
namespace GlobalTheory.FormVan
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (hI : IsAdicComplete I R)
    (Y : Over (Spec (CommRingCat.of R))) (hs : Smooth Y.hom) (hp : IsProjBy Y.hom) (M : LB Y.left) (hM : M.IsLB)
    (τ : LB.Sec M) (h : ∀ (e : ℕ) (z : (thickObj R I e Y).left) (k : M.ι),
      pullback.fst Y.hom (thick R I e) z ∈ M.U k → gs (pullback.fst Y.hom (thick R I e)) z (M.U k) (τ.f k) = 0)
    (k : M.ι) : τ.f k = 0 := by
  obtain ⟨s, hv⟩ := exists_pull_id τ
  have e : s = zeroSec _ := (GlobalTheory.SecAlg.existsUnique_sec R I hI Y hs hp M hM (fun _ => zeroSec _)
    (fun e z J _ => (sval_zeroSec _ _ _ z J).trans (sval_zeroSec _ _ _ z J).symm)).unique
    (fun e z J hJ => by
      have hm : (fstG I e Y).left z ∈ M.U (J ((fstG I e Y).left ≫ 𝟙 _)) := hJ ((fstG I e Y).left ≫ 𝟙 _)
      exact (hv _ _ z _ hm).trans ((h e z _ hm).trans (sval_zeroSec _ _ _ z J).symm))
    (fun e z J _ => (sval_zeroSec _ _ _ z J).trans (sval_zeroSec _ _ _ z J).symm)
  refine fn_ext fun y hy => ?_
  rw [← hv _ (𝟙 _) y (fun _ => k) hy, e, gs_zero]
  exact gs_zero _ _ _
end GlobalTheory.FormVan
