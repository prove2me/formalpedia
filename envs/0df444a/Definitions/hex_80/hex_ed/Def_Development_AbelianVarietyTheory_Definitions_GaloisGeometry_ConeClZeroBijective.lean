-- Prove2me | Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T06:46:36.317454+00:00
-- url     : https://prove2.me/theorems/80ed0ffd-6061-5431-b13b-953f8c55cfd1
-- title:
--   Cone Cl Zero Bijective
-- statement:
--   Definitions and structural lemmas for Cone Cl Zero Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ConeClZeroBijective.lean

import Mathlib
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_8f.hex_06.Thm_GlobalTheory_CechDR_SemiHom_mOm_dOm
import Theorems.hex_ae.hex_c3.Thm_GlobalTheory_CechDR_SemiHom_mOm_mOm
import Theorems.hex_98.hex_70.Thm_GlobalTheory_CechDR_SemiHom_of_algHom
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_4c.hex_44.Thm_GlobalTheory_HodgeCoh_totH_succ
import Theorems.hex_e9.hex_74.Thm_GlobalTheory_HodgeCoh_totH_zero
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_HodgeCoh_totV_zero
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.HodgeCoh.totH_succ
attribute [local simp] GlobalTheory.HodgeCoh.totH_zero
attribute [local simp] GlobalTheory.HodgeCoh.totV_zero
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
namespace GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
theorem zsmul_add_cancel {A : Type*} [AddCommGroup A] (x : A) : (1 : ℤ) • x + (-1 : ℤ) • x = 0 := by
  rw [one_smul, neg_one_smul, add_neg_cancel]
section Zero
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable (F : C ⥤ CommAlgCat.{0} R)
def ofTop (n : ℕ) : Term F 0 n →ₗ[R] Tot F n :=
  LinearMap.single R (fun b : Bidegree n ↦ Term F b.1.1 b.1.2) ⟨(0, n), zero_add n⟩
variable {F}
theorem ofTop_same {n : ℕ} (c : Term F 0 n) (h : 0 + n = n) : ofTop F n c ⟨(0, n), h⟩ = c :=
  Pi.single_eq_same (M := fun b : Bidegree n ↦ Term F b.1.1 b.1.2) _ _
theorem ofTop_mem_TotF {n : ℕ} (c : Term F 0 n) : ofTop F n c ∈ TotF F n n := fun b hb ↦
  Pi.single_eq_of_ne (M := fun b : Bidegree n ↦ Term F b.1.1 b.1.2)
    (fun e ↦ by rw [e] at hb; exact lt_irrefl _ hb) _
theorem ofTop_mem_ZF {n : ℕ} {c : Term F 0 n} (h1 : dH F 0 n c = 0) (h2 : dV F 0 n c = 0) :
    ofTop F n c ∈ ZF F n n := by
  refine ⟨ofTop_mem_TotF c, funext fun ⟨(a, q), h⟩ ↦ ?_⟩
  dsimp only at h
  have hH : totH F n (ofTop F n c) ⟨(a, q), h⟩ = 0 := by
    rcases a with _ | _ | a
    · rfl
    · obtain rfl : q = n := by omega
      rw [totH_succ, ofTop_same, h1]
    · rw [totH_succ, ofTop_mem_TotF c _ (by dsimp only; omega), map_zero]
  have hV : totV F n (ofTop F n c) ⟨(a, q), h⟩ = 0 := by
    rcases q with _ | q
    · rfl
    rcases a with _ | a
    · obtain rfl : q = n := by omega
      rw [totV_succ, ofTop_same, h2, smul_zero]
    · rw [totV_succ, ofTop_mem_TotF c _ (by dsimp only; omega), map_zero, smul_zero]
  rw [dTot_apply, hH, hV, add_zero]; rfl
end Zero
section Cone
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {C : Type u} [Category.{v} C] {F : C ⥤ CommAlgCat.{0} R}
  (e : ∀ T : C, B →ₐ[R] F.obj T) (he : ∀ ⦃T T' : C⦄ (φ : T ⟶ T') (b : B), mp F φ (e T b) = e T' b)
def coneTerm (q : ℕ) : Om R B q →ₗ[R] Term F 0 q :=
  LinearMap.pi fun s ↦ (SemiHom.of_algHom (e (s.obj (Fin.last 0)))).mOm q
include he in

theorem dH_coneTerm {q : ℕ} (ω : Om R B q) : dH F 0 q (coneTerm e q ω) = 0 := by
  funext s
  have k : ∀ i : Fin 2, ((OmF F q).map (CatH.toLast i s)).hom (coneTerm e q ω (CatH.face i s)) =
      (SemiHom.of_algHom (e (s.obj (Fin.last 1)))).mOm q ω := fun i ↦
    SemiHom.mOm_mOm _ (semiHom_mp F (CatH.toLast i s)) _ (he _) ω
  change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
    ((OmF F q).map (CatH.toLast i s)).hom (coneTerm e q ω (CatH.face i s)) = 0
  rw [Fin.sum_univ_two, k, k]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  exact zsmul_add_cancel _
theorem dV_coneTerm {q : ℕ} (ω : Om R B q) :
    dV F 0 q (coneTerm e q ω) = coneTerm e (q + 1) (dOm R B q ω) :=
  funext fun _ ↦ (SemiHom.mOm_dOm _ ω).symm
def coneZ (n : ℕ) : LinearMap.ker (dOm R B n) →ₗ[R] ZF F n n :=
  ((ofTop F n ∘ₗ coneTerm e n).domRestrict _).codRestrict _ fun ω ↦
    ofTop_mem_ZF (dH_coneTerm e he ω.1)
      (by rw [dV_coneTerm]; exact (congrArg (coneTerm e (n + 1)) ω.2).trans (map_zero _))
def coneF (n : ℕ) : LinearMap.ker (dOm R B n) →ₗ[R] HypF F n n := HypF.mk F n n ∘ₗ coneZ e he n
def coneCl (n : ℕ) : LinearMap.ker (dOm R B n) →ₗ[R] Hyp F n := HypF.toHyp F n n ∘ₗ coneF e he n
variable {T₀ : C} (hb : Function.Bijective (e T₀))
def backOm (q : ℕ) : Om R (F.obj T₀) q →ₗ[R] Om R B q :=
  (SemiHom.of_algHom (AlgEquiv.ofBijective _ hb).symm.toAlgHom).mOm q
end Cone
section Low
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ CommAlgCat.{0} R)
def fn0 (B : Type) [CommRing B] [Algebra R B] : Om R B 0 ≃ₗ[R] B :=
  (exteriorPower.zeroEquiv B Ω[B⁄R]).restrictScalars R
def fm1 (B : Type) [CommRing B] [Algebra R B] : Om R B 1 ≃ₗ[R] Ω[B⁄R] :=
  (exteriorPower.oneEquiv B Ω[B⁄R]).restrictScalars R
def toTot1 : Tot F 1 →ₗ[R] Tot1 F where
  toFun c := (fun _ T' φ ↦ fn0 (F.obj T') (c ⟨(1, 0), rfl⟩ (ComposableArrows.mk₁ φ)),
    fun T ↦ fm1 (F.obj T) (c ⟨(0, 1), rfl⟩ (ComposableArrows.mk₀ T)))
  map_add' _ _ := Tot1.ext (fun _ T' _ ↦ map_add (fn0 (F.obj T')) _ _)
    fun T ↦ map_add (fm1 (F.obj T)) _ _
  map_smul' _ _ := Tot1.ext (fun _ _ _ ↦ LinearEquiv.map_smul _ _ _) fun _ ↦ LinearEquiv.map_smul _ _ _
def toTot2 : Tot F 2 →ₗ[R] Tot2 F where
  toFun c := (fun _ _ T'' φ ψ ↦ fn0 (F.obj T'') (c ⟨(2, 0), rfl⟩ (ComposableArrows.mk₂ φ ψ)),
    fun _ T' φ ↦ fm1 (F.obj T') (c ⟨(1, 1), rfl⟩ (ComposableArrows.mk₁ φ)),
    fun T ↦ c ⟨(0, 2), rfl⟩ (ComposableArrows.mk₀ T))
  map_add' _ _ := Tot2.ext (fun _ _ T'' _ _ ↦ map_add (fn0 (F.obj T'')) _ _)
    (fun _ T' _ ↦ map_add (fm1 (F.obj T')) _ _) fun _ ↦ rfl
  map_smul' _ _ := Tot2.ext (fun _ _ _ _ _ ↦ LinearEquiv.map_smul _ _ _)
    (fun _ _ _ ↦ LinearEquiv.map_smul _ _ _) fun _ ↦ rfl
end Low
end GlobalTheory.HodgeCoh


