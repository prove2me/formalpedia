-- Prove2me | solution 1 for GlobalTheory.SiegelPower.kTriv_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:55:12.740214+00:00
-- url     : https://prove2.me/submissions/09392ac3-28cd-489b-8534-139951ed53c5

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_2c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxesStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDefStatement
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegel
import Theorems.hex_dc.hex_07.Thm_GlobalTheory_SiegelPower_biadd_one
import Theorems.hex_25.hex_29.Thm_GlobalTheory_SiegelPower_quad_mul
import Theorems.hex_40.hex_f3.Thm_GlobalTheory_SiegelPower_eq_one_of_det
import Theorems.hex_b6.hex_77.Thm_GlobalTheory_SiegelPower_pull_sharp
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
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
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelPower
open GlobalTheory.CechPic
variable {S : Scheme.{0}} {A G : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj G] {Pb : LB (G2 A).left} (hP : Pb.IsLB)
variable {n : ℕ} (pr : Fin n → (G ⟶ A)) (W : Matrix (Fin n) (Fin n) ℤ)
variable (hpr : ∀ u, IsMonHom (pr u))
  (hB : ∀ (T : Over S) (x x' y : T ⟶ A), bi hP (x * x') y = bi hP x y + bi hP x' y)
  (hs : ∀ (T : Over S) (x y : T ⟶ A), bi hP x y = bi hP y x)
include hpr hB hs
namespace GlobalTheory.SiegelPower
theorem _root_.solution (hu : ∀ (T : Over S) (y : Fin n → (T ⟶ A)), ∃! x : T ⟶ G, ∀ u, x ≫ pr u = y u)
    (hW : (W + W.transpose).det = 1)
    (hK : ∀ (T : Over S) (x : T ⟶ A), (∃ t : (Pb.pull (lift (snd A T ≫ x) (fst A T)).left).Gen, t.IsGen) → x = 1) :
    Out.KTriv G (sharp Pb pr W) := by
  have h : (sharp Pb pr W).IsLB := LB.isLB_linComb hP _ _
  intro R _ t x hx
  refine Over.OverMorphism.ext (Scheme.hom_ext_of_forall _ _ fun p => ?_)
  obtain ⟨V, hV, hc⟩ := hx p
  refine ⟨V, hV, ?_⟩
  let T : Over S := Over.mk t
  let j : Out.overRes (T := T) V ⟶ T := Out.overResι (T := T) V
  have hD : (Out.translDiff G (sharp Pb pr W) x).IsLB := LB.isLB_linComb h _ _
  have h₀ : pull ((fst T G).left ⁻¹ᵁ V).ι (cls _ hD) = 0 := (cls_eq_zero_iff (pull_isLB hD _)).2 hc
  have h₁ : ∀ (Z : Over S) (r : Z ⟶ Out.overRes (T := T) V) (a : Z ⟶ G),
      quad (bi hP) W (fun u => (r ≫ j ≫ x) ≫ pr u) +
        ∑ v, bi hP (∏ u, ((r ≫ j ≫ x) ≫ pr u) ^ (W + W.transpose) u v) (a ≫ pr v) = 0 := fun Z r a => by
    have e := IsOpenImmersion.lift_fac ((fst T G).left ⁻¹ᵁ V).ι (lift (r ≫ j) a).left (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact (congrArg (fun q => q.left z ∈ V) (lift_fst (r ≫ j) a)).mpr (r.left z).2)
    have e₁ : pull (lift (r ≫ j) a).left (cls _ hD) = 0 := by rw [← e, pull_comp, h₀, map_zero]
    have e₂ : cls _ hD = (1 : ℤ) • pull ((fst T G ≫ x) * snd T G).left (cls _ h) +
        (-1 : ℤ) • pull (snd T G).left (cls _ h) := (cls_linComb h _ _ hD).trans (Fin.sum_univ_two _)
    rw [e₂, one_smul, neg_smul, one_smul, map_add, map_neg, ← pull_comp, ← pull_comp, ← Over.comp_left,
      ← Over.comp_left, MonObj.comp_mul, lift_fst_assoc, lift_snd, pull_sharp hP, pull_sharp hP, Category.assoc] at e₁
    simp only [MonObj.mul_comp] at e₁
    rw [quad_mul (hB _) (hs _)] at e₁
    rw [← e₁]
    abel
  have h₂ : ∀ v, ∏ u, ((j ≫ x) ≫ pr u) ^ (W + W.transpose) u v = 1 := fun v => by
    refine hK _ _ ((cls_eq_zero_iff (pull_isLB hP _)).1 ?_)
    obtain ⟨a, ha, -⟩ := hu _ (Pi.mulSingle v (fst A (Out.overRes (T := T) V)))
    have one : ∀ y : A ⊗ Out.overRes (T := T) V ⟶ A, bi hP y 1 = 0 := fun y => by rw [hs, biadd_one (hB _)]
    have e₁ := h₁ _ (snd A _) 1
    have e₂ := h₁ _ (snd A _) a
    simp only [MonObj.one_comp, one, Finset.sum_const_zero, add_zero] at e₁
    rw [e₁, zero_add, Finset.sum_eq_single v (fun w _ hw => by rw [ha, Pi.mulSingle_eq_of_ne hw, one]) (by simp),
      ha, Pi.mulSingle_eq_same] at e₂
    refine Eq.trans (congrArg (fun q => bi hP q (fst A _)) ?_) e₂
    refine (map_prod (preHom (G := A) (snd A (Out.overRes (T := T) V))) _ _).trans (Finset.prod_congr rfl fun u _ => ?_)
    rw [map_zpow, Category.assoc (snd A _)]
    rfl
  have h₃ : j ≫ x = j ≫ 1 := by
    refine (hu _ fun _ => 1).unique (eq_one_of_det _ hW _ h₂) fun u => ?_
    rw [MonObj.comp_one, MonObj.one_comp]
  exact congrArg (fun q => q.left) h₃
end GlobalTheory.SiegelPower
