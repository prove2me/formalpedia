-- Prove2me | Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T17:07:36.57943+00:00
-- url     : https://prove2.me/theorems/bdb8cf55-03dd-5834-a207-1f5ccd958fb4
-- title:
--   Exists Is Pullback Base Change
-- statement:
--   Definitions and structural lemmas for Exists Is Pullback Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackBaseChange.lean

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_dd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_NatCardAlgHomEqFinrankOfIsReducedOfIsFractionRin
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dd.hex_de.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_add
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme mulN)
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbelianPDiv
open PDiv
variable {O : Type} [CommRing O] {A : Over (Sp O)} [GrpObj A]
def IsUnivTorsion (N : ℕ) {R : Type} [CommRing R] [Algebra O R] (y : SpAlg O R ⟶ A) : Prop :=
  y ^ N = 1 ∧ ∀ (B : Type) [CommRing B] [Algebra O B] (z : SpAlg O B ⟶ A), z ^ N = 1 →
    ∃! φ : R →ₐ[O] B, spOver φ ≫ y = z
section Scheme
variable {N : ℕ} {R : Type} [CommRing R] [Algebra O R]
end Scheme
namespace IsUnivTorsion
variable {N : ℕ} {R : Type} [CommRing R] [Algebra O R] {y : SpAlg O R ⟶ A} (h : IsUnivTorsion N y)
  {B : Type} [CommRing B] [Algebra O B]
include h
theorem comp_pow (φ : R →ₐ[O] B) : (spOver φ ≫ y) ^ N = 1 := by
  rw [← MonObj.comp_pow, h.1, MonObj.comp_one]
theorem inj {φ ψ : R →ₐ[O] B} (e : spOver φ ≫ y = spOver ψ ≫ y) : φ = ψ :=
  (h.2 B _ (h.comp_pow ψ)).unique e rfl
def lift (z : SpAlg O B ⟶ A) (hz : z ^ N = 1) : R →ₐ[O] B := (h.2 B z hz).exists.choose
theorem lift_y (z : SpAlg O B ⟶ A) (hz : z ^ N = 1) : spOver (h.lift z hz) ≫ y = z :=
  (h.2 B z hz).exists.choose_spec
theorem comp_lift_y {C : Type} [CommRing C] [Algebra O C] (f : B →ₐ[O] C) (z : SpAlg O B ⟶ A) (hz : z ^ N = 1) :
    spOver (f.comp (h.lift z hz)) ≫ y = spOver f ≫ z := by
  rw [← spOver_comp, Category.assoc, lift_y]
def counitMap : R →ₐ[O] O := h.lift 1 (one_pow _)
def antipodeMap : R →ₐ[O] R := h.lift y⁻¹ (by rw [inv_pow, h.1, inv_one])
theorem counitMap_y (f : O →ₐ[O] B) : spOver (f.comp h.counitMap) ≫ y = 1 := by
  rw [counitMap, comp_lift_y, MonObj.comp_one]
variable [IsCommMonObj A]
def comulMap : R →ₐ[O] R ⊗[O] R :=
  h.lift ((spOver Algebra.TensorProduct.includeLeft ≫ y) * (spOver Algebra.TensorProduct.includeRight ≫ y))
    (by rw [mul_pow, h.comp_pow, h.comp_pow, _root_.mul_one])
theorem comulMap_y (f : R ⊗[O] R →ₐ[O] B) : spOver (f.comp h.comulMap) ≫ y =
    (spOver (f.comp Algebra.TensorProduct.includeLeft) ≫ y) *
      (spOver (f.comp Algebra.TensorProduct.includeRight) ≫ y) := by
  rw [comulMap, comp_lift_y, MonObj.comp_mul, ← Category.assoc, ← Category.assoc, spOver_comp, spOver_comp]
theorem comulMap_y' (f : R ⊗[O] R →ₐ[O] B) (φ ψ : R →ₐ[O] B) (h₁ : ∀ a, f (a ⊗ₜ 1) = φ a)
    (h₂ : ∀ a, f (1 ⊗ₜ a) = ψ a) : spOver (f.comp h.comulMap) ≫ y = (spOver φ ≫ y) * (spOver ψ ≫ y) := by
  rw [comulMap_y, show f.comp Algebra.TensorProduct.includeLeft = φ from AlgHom.ext h₁,
    show f.comp Algebra.TensorProduct.includeRight = ψ from AlgHom.ext h₂]
@[reducible] def bialgebra : Bialgebra O R :=
  .ofAlgHom h.comulMap h.counitMap
    (h.inj (by
      let i₁ : R →ₐ[O] R ⊗[O] (R ⊗[O] R) := Algebra.TensorProduct.includeLeft
      let j : R ⊗[O] R →ₐ[O] R ⊗[O] (R ⊗[O] R) := Algebra.TensorProduct.includeRight
      let k : R ⊗[O] R →ₐ[O] R ⊗[O] (R ⊗[O] R) :=
        Algebra.TensorProduct.map (AlgHom.id O R) Algebra.TensorProduct.includeLeft
      rw [← AlgHom.comp_assoc, h.comulMap_y' _ (k.comp h.comulMap) (j.comp Algebra.TensorProduct.includeRight)
          (fun a => ?_) (fun a => by simp [j, Algebra.TensorProduct.one_def]),
        h.comulMap_y' (Algebra.TensorProduct.map (AlgHom.id O R) h.comulMap) i₁ (j.comp h.comulMap) (fun a => by simp [i₁]) (fun a => by simp [j]),
        h.comulMap_y' k i₁ (j.comp Algebra.TensorProduct.includeLeft) (fun a => by simp [k, i₁, Algebra.TensorProduct.one_def])
          (fun a => by simp [k, j]), h.comulMap_y j, _root_.mul_assoc]
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      generalize h.comulMap a = c
      induction c with
      | zero => simp
      | add c d hc hd => simp only [add_tmul, map_add, hc, hd]
      | tmul b c => simp [k]))
    (h.inj (by
      rw [h.comulMap_y' _ ((Algebra.ofId O _).comp h.counitMap) (Algebra.TensorProduct.lid O R).symm
        (fun a => by simp [Algebra.ofId_apply]) (fun a => by simp), counitMap_y, _root_.one_mul]))
    (h.inj (by
      rw [h.comulMap_y' _ (Algebra.TensorProduct.rid O O R).symm ((Algebra.ofId O _).comp h.counitMap)
        (fun a => by simp) (fun a => (Algebra.TensorProduct.includeRight (R := O) (A := R) (B := O)).commutes (h.counitMap a)),
        counitMap_y, _root_.mul_one]))
@[reducible] def hopfAlgebra : HopfAlgebra O R :=
  letI := h.bialgebra
  .ofAlgHom h.antipodeMap
    (h.inj (by
      refine (h.comulMap_y' _ h.antipodeMap (AlgHom.id O R)
        (fun a => (Algebra.TensorProduct.lift_tmul ..).trans (by simp))
        (fun a => (Algebra.TensorProduct.lift_tmul ..).trans (by simp))).trans
        (Eq.trans ?_ (h.counitMap_y _).symm)
      rw [antipodeMap, lift_y, spOver_id, Category.id_comp, inv_mul_cancel]))
    (h.inj (by
      refine (h.comulMap_y' _ (AlgHom.id O R) h.antipodeMap
        (fun a => (Algebra.TensorProduct.lift_tmul ..).trans (by simp))
        (fun a => (Algebra.TensorProduct.lift_tmul ..).trans (by simp))).trans
        (Eq.trans ?_ (h.counitMap_y _).symm)
      rw [antipodeMap, lift_y, spOver_id, Category.id_comp, mul_inv_cancel]))
theorem isCocomm : letI := h.hopfAlgebra; IsCocomm O R := by
  let _ := h.hopfAlgebra
  have e : (Algebra.TensorProduct.comm O R R).toAlgHom.comp h.comulMap = (AlgHom.id O _).comp h.comulMap :=
    h.inj (by
      rw [h.comulMap_y' _ Algebra.TensorProduct.includeRight Algebra.TensorProduct.includeLeft
        (fun a => by simp) (fun a => by simp), h.comulMap_y' _ Algebra.TensorProduct.includeLeft
        Algebra.TensorProduct.includeRight (fun a => by simp) (fun a => by simp), mul_comm])
  exact ⟨LinearMap.ext fun a => DFunLike.congr_fun e a⟩
end IsUnivTorsion
end GlobalTheory.AbelianPDiv


