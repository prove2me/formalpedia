-- Prove2me | solution 1 for GlobalTheory.InsepDescent.exists_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:18:58.515592+00:00
-- url     : https://prove2.me/submissions/c2b68275-e8ba-49fb-b49b-8917ec6ba89d

import Mathlib
import Definitions.hex_1c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoveringAndSmoothnessIffOfSeparableSplitting
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Definitions.hex_6d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteDvrTorusExtensionSpecialFibre
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableOfSurjective
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_d6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianTorusAfterSeparable
import Theorems.hex_d5.hex_5c.Thm_GlobalTheory_InsepDescent_torus_eq
import Theorems.hex_ec.hex_ee.Thm_GlobalTheory_FieldBaseChange_isMonHom_iff_of_isGrpPullback
import Theorems.hex_0f.hex_78.Thm_GlobalTheory_FieldModel_bcMap_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_bd.hex_de.Thm_GlobalTheory_SplitTorus_isGrpPullback_bcMap
import Theorems.hex_d1.hex_a1.Thm_GlobalTheory_TorusQuotientLift_Graded_exists_lift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_UU_bcMap_comp
import Theorems.hex_51.hex_20.Thm_GlobalTheory_UU_exists_tq_baseChange
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS GlobalTheory.UU GlobalTheory.TorusGrading GlobalTheory.TorusQuotientLift GlobalTheory.SplitTorus
noncomputable section
open GlobalTheory GlobalTheory.InsepDescent
namespace GlobalTheory.InsepDescent
theorem _root_.solution {S S' : Scheme.{0}} [Nonempty S'] {f : S' ⟶ S} [Flat f] [Surjective f] [QuasiCompact f]
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {p₁ p₂ : Sp R ⟶ S'} (hp : IsPullback p₁ p₂ f f)
    {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {G : Over S} [GrpObj G] {G' : Over S'}
    [GrpObj G'] {F : G'.left ⟶ G.left} (hF : IsGrpPullback G' G f F) (Q : TQ G' X) :
    ∃ i : splitTorus S X ⟶ G, IsMonHom i ∧ TorusCompat f F Q.i i := by
  have HR := isGrpPullback_pullback G (p₁ ≫ f)
  have lift : ∀ p : Sp R ⟶ S', p₁ ≫ f = p ≫ f → ∃ Q' : TQ ((Over.pullback (p₁ ≫ f)).obj G) X,
      Q'.i.left ≫ pullback.fst G.hom (p₁ ≫ f) = bcMap p X ≫ Q.i.left ≫ F := fun p e => by
    have w : pullback.fst G.hom (p₁ ≫ f) ≫ G.hom = pullback.snd G.hom (p₁ ≫ f) ≫ p ≫ f := by
      rw [pullback.condition, e]
    obtain ⟨φ, h₁, h₂⟩ := hF.1.exists_lift _ (pullback.snd G.hom (p₁ ≫ f) ≫ p) (w.trans (Category.assoc _ _ _).symm)
    obtain ⟨Q', hQ'⟩ := exists_tq_baseChange _ _ p X G' _ φ (hF.cancel (HR.congr e h₁.symm) h₂) Q
    refine ⟨Q', ?_⟩
    rw [← Category.assoc, torusCompat_iff.1 hQ', Category.assoc, h₁]
  obtain ⟨Q₁, h₁⟩ := lift p₁ rfl
  obtain ⟨Q₂, h₂⟩ := lift p₂ hp.w
  obtain ⟨δ, d₁, d₂⟩ := hp.exists_lift (𝟙 _) (𝟙 _) rfl
  have e : Q₁.i = Q₂.i := torus_eq Q₁ Q₂ δ (HR.1.hom_ext (by
    rw [Category.assoc, Category.assoc]
    erw [h₁, h₂]
    rw [← Category.assoc, ← Category.assoc _ (bcMap p₂ X), ← bcMap_comp, ← bcMap_comp, d₁, d₂]) (by
    rw [Category.assoc, Category.assoc, Over.w, Over.w]))
  rw [e, h₂] at h₁
  have hT := isPullback_bcMap f X
  have : Flat (bcMap f X) := MorphismProperty.of_isPullback hT.flip ‹Flat f›
  have : Surjective (bcMap f X) := MorphismProperty.of_isPullback hT.flip ‹Surjective f›
  have : QuasiCompact (bcMap f X) := MorphismProperty.of_isPullback hT.flip ‹QuasiCompact f›
  have hc : ∀ {Z : Scheme.{0}} (a b : Z ⟶ (splitTorus S' X).left), a ≫ bcMap f X = b ≫ bcMap f X →
      a ≫ Q.i.left ≫ F = b ≫ Q.i.left ≫ F := by
    intro Z a b h
    obtain ⟨z, z₁, z₂⟩ := hp.exists_lift (a ≫ (splitTorus S' X).hom) (b ≫ (splitTorus S' X).hom) (by
      rw [Category.assoc, Category.assoc, ← hT.w, reassoc_of% h])
    obtain ⟨c, c₁, c₂⟩ := (isPullback_bcMap p₁ X).exists_lift a z z₁.symm
    have c₃ : c ≫ bcMap p₂ X = b := hT.hom_ext
      (by rw [Category.assoc, ← bcMap_comp, ← hp.w, bcMap_comp, reassoc_of% c₁, h])
      (by rw [Category.assoc, bcMap_hom, reassoc_of% c₂, z₂])
    rw [← c₁, ← c₃, Category.assoc, Category.assoc, h₁]
  have hfac := EffectiveEpi.fac (bcMap f X) (Q.i.left ≫ F) hc
  let i : splitTorus S X ⟶ G := Over.homMk (EffectiveEpi.desc (bcMap f X) (Q.i.left ≫ F) hc) (by
    rw [← cancel_epi (bcMap f X), ← Category.assoc, hfac, Category.assoc, hF.1.w, Over.w_assoc, bcMap_hom])
  exact ⟨i, (FieldBaseChange.isMonHom_iff_of_isGrpPullback (isGrpPullback_bcMap f X) hF Q.i i hfac).1 Q.i_hom,
    torusCompat_iff.2 hfac⟩
end GlobalTheory.InsepDescent
