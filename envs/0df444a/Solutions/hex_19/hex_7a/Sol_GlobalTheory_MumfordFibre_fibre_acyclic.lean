-- Prove2me | solution 1 for GlobalTheory.MumfordFibre.fibre_acyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:29:17.194508+00:00
-- url     : https://prove2.me/submissions/98530456-880c-4378-b25d-20b68cf3d8a1

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBPullIsoOfIsOpenImmersion
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_5c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TranslateDivAdditive
import Definitions.hex_07.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechComplexAcyclicAdditiveLineBundleNoSectionsStatement
import Definitions.hex_c8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SectionsTranslationDifferenceEqZeroStatement
import Definitions.hex_d7.hex_90.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleFibreCechAcyclicOffOrigin
import Theorems.hex_d9.hex_ac.Thm_GlobalTheory_MumfordFibre_lbIso_pull_translDiff
import Theorems.hex_3d.hex_54.Thm_GlobalTheory_AbLaw_cechLB_pull_iso_of_isOpenImmersion
import Theorems.hex_86.hex_b0.Thm_GlobalTheory_AbProj_abelian_projective_baseChange
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_T_cechComplex_acyclic_additiveLineBundle_noSections
import Theorems.hex_96.hex_6a.Thm_GlobalTheory_T_sections_translationDifference_eq_zero
import Theorems.hex_31.hex_39.Thm_GlobalTheory_TranslateAdditive_translate_div_additive
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.MumfordFibre
namespace GlobalTheory.MumfordFibre
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (t : Spec (CommRingCat.of K) ⟶ P.A.left) (Y : Scheme.{0}) (π : Y ⟶ (P.A ⊗ P.A).left) (f : Y ⟶ Spec (CommRingCat.of K)), IsPullback π f (fst P.A P.A).left t → t ≫ P.A.hom = 𝟙 _ → t ≠ η[P.A].left → ∀ (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → Y.Opens), (∀ i, IsAffineOpen (D i)) → ⨆ i, D i = ⊤ → (cechLB f ((translDiff P.A P.L (𝟙 P.A)).pull π) D).Acyclic := by
  intro K _ _ P t Y π f hπ ht hne κ _ _ D hD hcov
  have hpb := ((GlobalTheory.AbProj.abelian_projective_baseChange K P).2 K t Y π f hπ).2.2.2.2.2
  rw [ht] at hpb
  let x : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ P.A := Over.homMk t ht
  have hx : x ≠ η[P.A] := fun h => hne (congrArg (·.left) h)
  have hw : π ≫ (P.A ⊗ P.A).hom = f := by
    rw [← Over.w (fst P.A P.A), ← Category.assoc, hπ.w, Category.assoc, ht, Category.comp_id]
  let p : Over.mk f ⟶ P.A ⊗ P.A := Over.homMk π hw
  have hp : p ≫ fst P.A P.A = toUnit _ ≫ x := by
    ext1
    exact hπ.w
  obtain ⟨w, hwg⟩ := lbIso_pull_translDiff P.isLB p x hp
  let e : Y ⟶ P.A.left := π ≫ (snd P.A P.A).left
  have : IsIso e := hpb.isIso_fst_of_isIso
  have he : e ≫ P.A.hom = f := hpb.w.trans (Category.comp_id _)
  have hM := LB.isLB_linComb P.isLB (K := Fin 2)
    ![(lift (toUnit P.A ≫ x) (𝟙 P.A) ≫ μ[P.A]).left, 𝟙 P.A.left] ![1, -1]
  have hac := GlobalTheory.T.cechComplex_acyclic_additiveLineBundle_noSections K P _ hM (GlobalTheory.TranslateAdditive.translate_div_additive K P x)
    (GlobalTheory.T.sections_translationDifference_eq_zero K P x hx) κ (fun i => inv e ⁻¹ᵁ D i) (fun i => (hD i).preimage_of_isIso _)
    (by rw [← Scheme.Hom.preimage_iSup, hcov]; rfl)
  obtain ⟨i₁⟩ := cechLB_pull_iso_of_isOpenImmersion K _ P.A.hom _ Y e κ (fun i => inv e ⁻¹ᵁ D i) hM
    (fun i => by rw [Scheme.Hom.opensRange_of_isIso]; exact le_top)
  have hD' : (fun i => e ⁻¹ᵁ inv e ⁻¹ᵁ D i) = D := funext fun i => by
    rw [← Scheme.Hom.comp_preimage, IsIso.hom_inv_id]; rfl
  rw [he, hD'] at i₁
  have i₂ := cechLBCongr f D (LB.isLB_pull hM e)
    (LB.isLB_pull (L := translDiff P.A P.L (𝟙 P.A)) (LB.isLB_linComb P.isLB _ _) π) w hwg
  exact fun n => (hac n).of_iso (i₁.symm ≪≫ i₂)
end GlobalTheory.MumfordFibre
