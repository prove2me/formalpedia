-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericTorus.exists_zeroScheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:33:09.573425+00:00
-- url     : https://prove2.me/submissions/133c0446-623e-4108-884c-a3ca246789ee

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibre
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_ZJ_SplitPull_appTop_appLE
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericTorus
open GlobalTheory.ZJ.SplitPull
namespace GlobalTheory.ZJ.GenericTorus
theorem _root_.solution (X : Scheme.{0}) (W : X.Opens) (hW : IsAffineOpen W) {J : Type} (f : J → Γ(X, W)) :
    ∃ (Z : Scheme.{0}) (_ : IsAffine Z) (κ : Z ⟶ X) (_ : IsImmersion κ), ∀ (Y : Scheme.{0}) (k : Y ⟶ X),
      (∃ h : ⊤ ≤ k ⁻¹ᵁ W, ∀ j, (k.appLE W ⊤ h).hom (f j) = 0) ↔ ∃ l, k = l ≫ κ := by
  let I : Ideal Γ(X, W) := Ideal.span (Set.range f)
  let q : Γ(X, W) ⟶ CommRingCat.of (Γ(X, W) ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have : IsClosedImmersion (Spec.map q) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨_, inferInstance, Spec.map q ≫ hW.fromSpec, inferInstance, fun Y k => ⟨?_, ?_⟩⟩
  · rintro ⟨h, hf⟩
    let φ : CommRingCat.of (Γ(X, W) ⧸ I) ⟶ Γ(Y, ⊤) := CommRingCat.ofHom (Ideal.Quotient.lift I (k.appLE W ⊤ h).hom
      fun a ha => (Ideal.span_le (I := RingHom.ker (k.appLE W ⊤ h).hom)).2 (by rintro _ ⟨j, rfl⟩; exact hf j) ha)
    refine ⟨Y.topIso.inv ≫ (⊤ : Y.Opens).toSpecΓ ≫ Spec.map φ, ?_⟩
    have e : q ≫ φ = k.appLE W ⊤ h := rfl
    rw [Category.assoc, Category.assoc, ← Spec.map_comp_assoc, e, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
      IsAffineOpen.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι]
    simp
  · rintro ⟨l, rfl⟩
    have h0 : ⊤ ≤ hW.fromSpec ⁻¹ᵁ W := hW.fromSpec_preimage_self.ge
    have h1 : ⊤ ≤ (l ≫ Spec.map q ≫ hW.fromSpec) ⁻¹ᵁ W := fun x _ => h0 (Set.mem_univ _)
    refine ⟨h1, fun j => ?_⟩
    rw [← appTop_appLE (l ≫ Spec.map q) hW.fromSpec _ (Category.assoc _ _ _).symm W h0 h1]
    have e : hW.fromSpec.appLE W ⊤ h0 = (Scheme.ΓSpecIso Γ(X, W)).inv := by
      rw [Scheme.Hom.appLE, hW.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      exact (congrArg (_ ≫ (Spec Γ(X, W)).presheaf.map ·) (Subsingleton.elim _ (𝟙 _))).trans (by simp)
    have e2 := congrArg (fun g => g.hom (f j)) (Scheme.ΓSpecIso_inv_naturality q)
    have e3 : q.hom (f j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, e3, map_zero] at e2
    rw [e, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, ← e2, map_zero]
end GlobalTheory.ZJ.GenericTorus
