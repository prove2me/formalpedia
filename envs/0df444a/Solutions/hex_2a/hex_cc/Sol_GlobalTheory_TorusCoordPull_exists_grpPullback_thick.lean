-- Prove2me | solution 1 for GlobalTheory.TorusCoordPull.exists_grpPullback_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:30:14.791419+00:00
-- url     : https://prove2.me/submissions/36d0e252-98d5-490b-9b81-f9af7447d904

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_9e.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_CancelSecAct
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Theorems.hex_16.hex_8c.Thm_GlobalTheory_TorusCoordPull_mono_thick
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusCoordPull
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR TopologicalSpace
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
omit [IsDomain R] [IsDomain R']
namespace GlobalTheory.TorusCoordPull
theorem _root_.solution (φ : R →+* R') (I : Ideal R) (I' : Ideal R')
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
    {G' : Over (Spec (CommRingCat.of R'))} [GrpObj G'] [IsCommMonObj G']
    (bc : G' ≅ (Over.pullback (specOf φ)).obj G) (hbc : IsMonHom bc.hom) (e : ℕ)
    (h : (thickObj R' I' e G').left ⟶ (thickObj R I e G).left)
    (hh : h ≫ pullback.fst G.hom (thick R I e) =
      pullback.fst G'.hom (thick R' I' e) ≫ (bc.hom.left ≫ pullback.fst G.hom (specOf φ))) :
    ∃ σ : Spec (CommRingCat.of (R' ⧸ I' ^ (e + 1))) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1))),
      IsGrpPullback (thickObj R' I' e G') (thickObj R I e G) σ h := by
  have := mono_thick I e
  have b : IsGrpPullback G' G (specOf φ) (bc.hom.left ≫ pullback.fst G.hom (specOf φ)) :=
    ((isGrpPullback_of_iso bc).comp (isGrpPullback_pullback G (specOf φ))).congr (Category.id_comp _) rfl
  have n := (isGrpPullback_pullback G' (thick R' I' e)).comp b
  have g₀ := isGrpPullback_pullback G (thick R I e)
  have k : (h ≫ (thickObj R I e G).hom) ≫ thick R I e = (thickObj R' I' e G').hom ≫ thick R' I' e ≫ specOf φ := by
    rw [Category.assoc, ← g₀.1.w, ← Category.assoc, hh, n.1.w]
  have u : η[thickObj R' I' e G'].left ≫ (thickObj R' I' e G').hom = 𝟙 _ := Over.w _
  let σ : Spec (CommRingCat.of (R' ⧸ I' ^ (e + 1))) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1))) :=
    η[thickObj R' I' e G'].left ≫ h ≫ (thickObj R I e G).hom
  have s : σ ≫ thick R I e = thick R' I' e ≫ specOf φ :=
    (Category.assoc _ _ _).trans ((congrArg (η[thickObj R' I' e G'].left ≫ ·) k).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) u).trans (Category.id_comp _))))
  refine ⟨σ, g₀.cancel (n.congr s.symm hh.symm) ?_⟩
  rw [← cancel_mono (thick R I e), k, Category.assoc, s]
end GlobalTheory.TorusCoordPull
