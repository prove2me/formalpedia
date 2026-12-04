-- Prove2me | solution 1 for GlobalTheory.ZM.BuildAdd.graph_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:02:12.053632+00:00
-- url     : https://prove2.me/submissions/39e56a30-f831-44bc-82cb-fef8a6eee30f

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ac.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjProperRelAmpleOfProjectiveCoordinateRep
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_a9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinatesPullIsoNonzeroLocusStatement
import Definitions.hex_f7.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyMorphismFromVeryDenseGraphsStatement
import Definitions.hex_78.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdditionGraphThetaObjectCutOutBoundedDegreeStatement
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_69.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFamilyAdditionMorphismThetaLevel
import Theorems.hex_fb.hex_8d.Thm_GlobalTheory_ZM_BuildAdd_graphIdeal_eq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f8.hex_89.Thm_GlobalTheory_T_sectionCoordinates_pull_iso_nonzeroLocus
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_4d.hex_6c.Thm_GlobalTheory_ZV_GraphSystem_graphIdeal_eq
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.BuildAdd
namespace GlobalTheory.ZM.BuildAdd
theorem _root_.solution {R K D : Type} [CommRing R] [Field K] (x : R →+* K) (Z : Over (Sp R)) (M : LB Z.left)
    (th : D → M.Sec) (M₂ : LB (Z ⊗ Z).left) (th₂ : D × D → M₂.Sec) (hM₂ : M₂.IsLB)
    (hseg : ∀ (T : Type) [CommRing T] (y : Sp T ⟶ (Z ⊗ Z).left) (v₁ v₂ : D → T), SecCoord M th (y ≫ (fst Z Z).left) v₁ →
      SecCoord M th (y ≫ (snd Z Z).left) v₂ → SecCoord M₂ th₂ y (fun i => v₁ i.1 * v₂ i.2))
    (A : Over (Sp K)) [GrpObj A] (φ : A.left ⟶ Z.left) (L : LB (Over.mk (𝟙 (Sp K)) ⊗ A).left) (σ : D → L.Sec)
    (hσ : ∀ (T : Type) [CommRing T] (y : Sp T ⟶ (Over.mk (𝟙 (Sp K)) ⊗ A).left) (w : D → T),
      SecCoord L σ y w ↔ SecCoord M th (y ≫ (snd (Over.mk (𝟙 (Sp K))) A).left ≫ φ) w)
    (e : (A ⊗ A).left ⟶ pullback (Z ⊗ Z).hom (spMap x)) [IsIso e]
    (hsq : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsSquare φ (e ≫ pullback.fst _ _)) (he : e ≫ pullback.snd _ _ = (A ⊗ A).hom)
    (f : pullback (Z ⊗ Z).hom (spMap x) ⟶ Z.left) (hf : e ≫ f = (μ[A]).left ≫ φ) :
    ∃ (N₂ : LB ((Over.mk (𝟙 (Sp K)) ⊗ A) ⊗ (Over.mk (𝟙 (Sp K)) ⊗ A)).left) (t₂ : D × D → N₂.Sec), N₂.IsLB ∧
      (∀ (T : Type) [CommRing T] (y : Sp T ⟶ ((Over.mk (𝟙 (Sp K)) ⊗ A) ⊗ (Over.mk (𝟙 (Sp K)) ⊗ A)).left) (v₁ v₂ : D → T),
        SecCoord L σ (y ≫ (fst (Over.mk (𝟙 (Sp K)) ⊗ A) (Over.mk (𝟙 (Sp K)) ⊗ A)).left) v₁ → SecCoord L σ (y ≫ (snd (Over.mk (𝟙 (Sp K)) ⊗ A) (Over.mk (𝟙 (Sp K)) ⊗ A)).left) v₂ →
        SecCoord N₂ t₂ y (fun i => v₁ i.1 * v₂ i.2)) ∧
      graphIdeal ((Over.mk (𝟙 (Sp K)) ⊗ A) ⊗ (Over.mk (𝟙 (Sp K)) ⊗ A)).hom N₂ t₂ (𝟙 _) L σ
        (lift (toUnit _ ≫ (Over.homMk (𝟙 _) (by simp) : 𝟙_ (Over (Sp K)) ⟶ Over.mk (𝟙 (Sp K))))
          ((fst (Over.mk (𝟙 (Sp K)) ⊗ A) (Over.mk (𝟙 (Sp K)) ⊗ A) ≫ snd _ A) * (snd (Over.mk (𝟙 (Sp K)) ⊗ A) (Over.mk (𝟙 (Sp K)) ⊗ A) ≫ snd _ A))).left =
      graphIdeal (pullback.snd (Z ⊗ Z).hom (spMap x)) M₂ th₂ (pullback.fst _ _) M th f := by
  set r := snd (Over.mk (𝟙 (Sp K))) A with hr
  let q : (Over.mk (𝟙 (Sp K)) ⊗ A) ⊗ (Over.mk (𝟙 (Sp K)) ⊗ A) ⟶ A ⊗ A := r ⊗ₘ r
  have : IsIso q := inferInstanceAs (IsIso (r ⊗ₘ r))
  have : IsIso q.left := inferInstanceAs (IsIso ((Over.forget _).map q))
  have q₁ : q.left ≫ (fst A A).left = (fst (Over.mk (𝟙 (Sp K)) ⊗ A) (Over.mk (𝟙 (Sp K)) ⊗ A)).left ≫ r.left := by
    rw [← Over.comp_left, ← Over.comp_left]; simp [q]
  have q₂ : q.left ≫ (snd A A).left = (snd (Over.mk (𝟙 (Sp K)) ⊗ A) (Over.mk (𝟙 (Sp K)) ⊗ A)).left ≫ r.left := by
    rw [← Over.comp_left, ← Over.comp_left]; simp [q]
  have s₁ := hsq.1
  have s₂ := hsq.2
  obtain ⟨t₂, ht₂⟩ := (GlobalTheory.T.sectionCoordinates_pull_iso_nonzeroLocus _ M₂ _ th₂ hM₂).1 _ (q.left ≫ e ≫ pullback.fst _ _)
  refine ⟨_, t₂, pull_isLB hM₂ _, fun T _ y v₁ v₂ k₁ k₂ => ?_, ?_⟩
  · rw [ht₂]
    rw [hσ] at k₁ k₂
    apply hseg
    · rw [Category.assoc, Category.assoc, s₁, reassoc_of% q₁]
      simpa only [Category.assoc] using k₁
    · rw [Category.assoc, Category.assoc, s₂, reassoc_of% q₂]
      simpa only [Category.assoc] using k₂
  · refine graphIdeal_eq (q.left ≫ e) _ _ ?_ _ _ _ _ _ _ _ _ _ _ _ _ (fun T _ y v => ?_) (fun T _ y v => ?_)
    · rw [Category.assoc, he, Over.w]
    · rw [ht₂, Category.comp_id, Category.assoc]
    · rw [hσ, Category.assoc, Category.assoc, hf, ← Over.comp_left_assoc, ← Over.comp_left_assoc, hr, lift_snd,
        Hom.mul_def, lift_fst_comp_snd_comp]
end GlobalTheory.ZM.BuildAdd
