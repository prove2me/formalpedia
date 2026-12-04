-- Prove2me | Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T08:29:58.649661+00:00
-- url     : https://prove2.me/theorems/3332d89c-f72d-512a-b2b0-c494274a7f13
-- title:
--   Is Quasicoherent Eigen Quot
-- statement:
--   Definitions and structural lemmas for Is Quasicoherent Eigen Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsQuasicoherentEigenQuot.lean

import Mathlib
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_2e.hex_c4.Thm_GlobalTheory_smul_hom_def
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
namespace GlobalTheory.VB
open scoped TensorProduct
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens}
section Eigen
variable {O : Type} [CommRing O] (ρ : O →+* End F) (ρ' : O →+* End G) (ρ'' : O →+* End H)
  (σ : O →+* Γ(X, ⊤))
abbrev act (a : O) : F ⟶ F := ρ a
def ActsThrough : Prop := ∀ a, act ρ a = smulHom F (σ a)
def IsEquivariant (φ : F ⟶ G) : Prop := ∀ a, act ρ a ≫ φ = φ ≫ act ρ' a
def eigenSub : Sub F := Sub.iInf fun a => Sub.ker (act ρ a - smulHom F (σ a))
def eigen : X.Modules := (eigenSub ρ σ).toMod
def eigenι : eigen ρ σ ⟶ F := (eigenSub ρ σ).incl
instance mono_eigenι : Mono (eigenι ρ σ) := (eigenSub ρ σ).mono_incl
variable {ρ σ} in

theorem mem_eigenSub_iff {s : Γ(F, V)} : s ∈ (eigenSub ρ σ).sec V ↔
    ∀ a, (act ρ a).app V s = resG X (le_top : V ≤ ⊤) (σ a) • s :=
  (Submodule.mem_iInf _).trans (forall_congr' fun _ => sub_eq_zero)
theorem eigenι_act (a : O) : eigenι ρ σ ≫ act ρ a = σ a • eigenι ρ σ := by
  ext V s : 3
  exact mem_eigenSub_iff.1 ((eigenSub ρ σ).incl_app_mem s) a
variable {ρ σ} in

def eigenLift (φ : G ⟶ F) (h : ∀ a, φ ≫ act ρ a = σ a • φ) : G ⟶ eigen ρ σ :=
  (eigenSub ρ σ).lift φ fun V s => mem_eigenSub_iff.2 fun a => congr(($(h a)).app V s)
@[reassoc (attr := simp)] theorem eigenLift_ι (φ : G ⟶ F) (h : ∀ a, φ ≫ act ρ a = σ a • φ) :
    eigenLift φ h ≫ eigenι ρ σ = φ := rfl
variable {ρ ρ'} in

def eigenMap {φ : F ⟶ G} (h : IsEquivariant ρ ρ' φ) : eigen ρ σ ⟶ eigen ρ' σ :=
  eigenLift (eigenι ρ σ ≫ φ) fun a => by
    rw [Category.assoc, ← h a, ← Category.assoc, eigenι_act, Linear.smul_comp]
variable {ρ ρ'} in

@[reassoc (attr := simp)] theorem eigenMap_ι {φ : F ⟶ G} (h : IsEquivariant ρ ρ' φ) :
    eigenMap σ h ≫ eigenι ρ' σ = eigenι ρ σ ≫ φ := rfl
variable (F) in

def scalarAct : O →+* End F := (smulEnd F).comp σ
def eigenQuot : X.Modules :=
  cokernel (Sigma.desc fun a : O => act ρ a - smulHom F (σ a) : ∐ (fun _ : O => F) ⟶ F)
def eigenπ : F ⟶ eigenQuot ρ σ := cokernel.π _
instance epi_eigenπ : Epi (eigenπ ρ σ) := inferInstanceAs (Epi (cokernel.π _))
variable {ρ σ} in

def eigenDesc (φ : F ⟶ G) (h : ∀ a, act ρ a ≫ φ = σ a • φ) : eigenQuot ρ σ ⟶ G :=
  cokernel.desc _ φ (Sigma.hom_ext _ _ fun a => by
    rw [Sigma.ι_desc_assoc, comp_zero, Preadditive.sub_comp, h a, smulHom_comp]
    exact sub_self _)
@[reassoc (attr := simp)] theorem eigenπ_desc (φ : F ⟶ G) (h : ∀ a, act ρ a ≫ φ = σ a • φ) :
    eigenπ ρ σ ≫ eigenDesc φ h = φ := cokernel.π_desc _ _ _
instance isQuasicoherent_eigenQuot [F.IsQuasicoherent] : (eigenQuot ρ σ).IsQuasicoherent :=
  QCoh.isQuasicoherent_cokernel _
instance isFiniteQC_eigenQuot [IsFiniteQC F] : IsFiniteQC (eigenQuot ρ σ) :=
  QCoh.isFiniteQC_cokernel _
def dualAct : O →+* End (dual F) where
  toFun a := dualMap (act ρ a)
  map_one' := by rw [act, map_one]; exact dualMap_id
  map_mul' a b := by rw [act, mul_comm, map_mul]; exact dualMap_comp _ _
  map_zero' := by rw [act, map_zero]; exact dualMap_zero
  map_add' a b := by rw [act, map_add]; exact dualMap_add _ _
@[simp] theorem act_dualAct (a : O) : act (dualAct ρ) a = dualMap (act ρ a) := rfl
theorem pullback_map_smulHom (f : Y ⟶ X) (a : Γ(X, ⊤)) :
    (Scheme.Modules.pullback f).map (smulHom F a) = smulHom _ (f.appTop a) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, pushforward_map_smulHom]
  exact ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality _).symm.trans
    (smulHom_comp _ _)
theorem pullback_map_smul (f : Y ⟶ X) (a : Γ(X, ⊤)) (φ : F ⟶ G) :
    (Scheme.Modules.pullback f).map (a • φ) =
      (f.appTop a : Γ(Y, ⊤)) • (Scheme.Modules.pullback f).map φ := by
  rw [smul_hom_def, smul_hom_def, Functor.map_comp, pullback_map_smulHom]
def pullAct (f : Y ⟶ X) : O →+* End ((Scheme.Modules.pullback f).obj F) where
  toFun a := (Scheme.Modules.pullback f).map (act ρ a)
  map_one' := by rw [act, map_one]; exact CategoryTheory.Functor.map_id _ _
  map_mul' a b := by rw [act, map_mul]; exact Functor.map_comp _ _ _
  map_zero' := by rw [act, map_zero]; exact Functor.map_zero _ _ _
  map_add' a b := by rw [act, map_add]; exact Functor.map_add _
@[simp] theorem act_pullAct (f : Y ⟶ X) (a : O) :
    act (pullAct ρ f) a = (Scheme.Modules.pullback f).map (act ρ a) := rfl
variable {ρ σ} in

theorem ActsThrough.pullback (h : ActsThrough ρ σ) (f : Y ⟶ X) :
    ActsThrough (pullAct ρ f) (f.appTop.hom.comp σ) := fun a => by
  rw [act_pullAct, h a, pullback_map_smulHom]; rfl
variable {ρ ρ'} in

theorem IsEquivariant.pullback {φ : F ⟶ G} (h : IsEquivariant ρ ρ' φ) (f : Y ⟶ X) :
    IsEquivariant (pullAct ρ f) (pullAct ρ' f) ((Scheme.Modules.pullback f).map φ) := fun a => by
  rw [act_pullAct, act_pullAct, ← Functor.map_comp, ← Functor.map_comp, h a]
def pullbackEigenHom (f : Y ⟶ X) : (Scheme.Modules.pullback f).obj (eigen ρ σ) ⟶
    eigen (pullAct ρ f) (f.appTop.hom.comp σ) :=
  eigenLift ((Scheme.Modules.pullback f).map (eigenι ρ σ)) fun a => by
    rw [act_pullAct, ← Functor.map_comp, eigenι_act, pullback_map_smul]; rfl
@[reassoc (attr := simp)] theorem pullbackEigenHom_ι (f : Y ⟶ X) :
    pullbackEigenHom ρ σ f ≫ eigenι _ _ = (Scheme.Modules.pullback f).map (eigenι ρ σ) := rfl
end Eigen
section Split
variable {O : Type} [CommRing O] {k : Type} [Field k] {ι : Type}
variable (X) in

abbrev scal [Algebra k Γ(X, ⊤)] (σ : O →+* k) : O →+* Γ(X, ⊤) := (algebraMap k Γ(X, ⊤)).comp σ
def splitMap (σ : ι → (O →+* k)) : k ⊗[ℤ] O →ₐ[k] (ι → k) :=
  Algebra.TensorProduct.lift (Algebra.ofId k (ι → k)) (Pi.ringHom σ).toIntAlgHom
    fun _ _ => Commute.all _ _
@[simp] theorem splitMap_tmul (σ : ι → (O →+* k)) (c : k) (a : O) (j : ι) :
    splitMap σ (c ⊗ₜ a) j = c * σ j a := rfl
def IsSplitBy (σ : ι → (O →+* k)) : Prop := Function.Bijective (splitMap σ)
variable {σ : ι → (O →+* k)}
variable [Algebra k Γ(X, ⊤)] (ρ : O →+* End F)
variable (k) in

def tensorAct : k ⊗[ℤ] O →+* End F :=
  letI : Algebra ℤ (End F) := Ring.toIntAlgebra _
  (Algebra.TensorProduct.lift ((smulEnd F).comp (algebraMap k Γ(X, ⊤))).toIntAlgHom ρ.toIntAlgHom
    fun _ a => (smulHom_comp (act ρ a) _).symm).toRingHom
theorem act_tensorAct_tmul (c : k) (a : O) :
    act (tensorAct k ρ) (c ⊗ₜ a) = algebraMap k Γ(X, ⊤) c • act ρ a := rfl
theorem eigenι_tensorAct (j : ι) (x : k ⊗[ℤ] O) :
    eigenι ρ (scal X (σ j)) ≫ act (tensorAct k ρ) x =
      algebraMap k Γ(X, ⊤) (splitMap σ x j) • eigenι ρ (scal X (σ j)) := by
  induction x with
  | zero => simp only [act, map_zero, Pi.zero_apply, zero_smul]; exact comp_zero
  | tmul c a => rw [act_tensorAct_tmul, Linear.comp_smul, eigenι_act, splitMap_tmul, map_mul,
      mul_smul]; rfl
  | add x y hx hy =>
    rw [map_add, Pi.add_apply, map_add, add_smul, ← hx, ← hy, ← Preadditive.comp_add, act, map_add]
namespace IsSplitBy
variable [DecidableEq ι] (h : IsSplitBy σ)
def idem (j : ι) : k ⊗[ℤ] O := (AlgEquiv.ofBijective _ h).symm (Pi.single j 1)
@[simp] theorem splitMap_idem (j : ι) : splitMap σ (h.idem j) = Pi.single j 1 :=
  (AlgEquiv.ofBijective _ h).apply_symm_apply _
theorem tmul_mul_idem (j : ι) (a : O) :
    ((1 : k) ⊗ₜ[ℤ] a) * h.idem j = (σ j a ⊗ₜ[ℤ] (1 : O)) * h.idem j :=
  h.1 (funext fun i => by
    by_cases e : i = j <;> simp [e])
theorem idem_act (j : ι) (a : O) : act (tensorAct k ρ) (h.idem j) ≫ act ρ a =
    scal X (σ j) a • act (tensorAct k ρ) (h.idem j) := by
  have := congrArg (tensorAct k ρ) (h.tmul_mul_idem j a)
  rw [map_mul, map_mul] at this
  change _ ≫ act (tensorAct k ρ) _ = _ ≫ act (tensorAct k ρ) _ at this
  rw [act_tensorAct_tmul, act_tensorAct_tmul, map_one, one_smul, Linear.comp_smul, act, act,
    map_one] at this
  exact this.trans (congrArg _ (Category.comp_id _))
def proj (j : ι) : F ⟶ eigen ρ (scal X (σ j)) :=
  eigenLift (act (tensorAct k ρ) (h.idem j)) (h.idem_act ρ j)
theorem proj_ι (j : ι) : h.proj ρ j ≫ eigenι _ _ = act (tensorAct k ρ) (h.idem j) := rfl
@[reassoc (attr := simp)] theorem ι_proj (j : ι) : eigenι _ _ ≫ h.proj ρ j = 𝟙 _ := by
  rw [← cancel_mono (eigenι ρ (scal X (σ j))), Category.assoc, proj_ι, eigenι_tensorAct]
  simp
@[reassoc] theorem ι_proj_ne {i j : ι} (hij : i ≠ j) :
    eigenι ρ (scal X (σ i)) ≫ h.proj ρ j = 0 := by
  rw [← cancel_mono (eigenι ρ (scal X (σ j))), Category.assoc, proj_ι, eigenι_tensorAct]
  simp [hij]
variable [Fintype ι]
theorem sum_proj_ι : ∑ j, h.proj ρ j ≫ eigenι _ _ = 𝟙 F := by
  have : ∑ j, h.idem j = 1 := h.1 (by
    rw [map_sum, map_one]; simp only [splitMap_idem]; exact Finset.univ_sum_single (1 : ι → k))
  have e := congrArg (tensorAct k ρ) this
  rw [map_sum, map_one] at e
  exact e
def decompose [HasBiproduct fun j => eigen ρ (scal X (σ j))] :
    F ≅ ⨁ fun j => eigen ρ (scal X (σ j)) where
  hom := biproduct.lift (h.proj ρ)
  inv := biproduct.desc fun j => eigenι ρ (scal X (σ j))
  hom_inv_id := by rw [biproduct.lift_desc, sum_proj_ι]
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    by_cases e : i = j
    · subst e; simp
    · simp [h.ι_proj_ne ρ e, biproduct.ι_π_ne _ e]
end IsSplitBy
end Split
section Frobenius
variable (p : ℕ) [Fact p.Prime]
variable (X) in

def frob (h : (p : Γ(X, ⊤)) = 0) : X ⟶ X := SS.FrobField.absFrob X p 1 Fact.out h
variable (h : (p : Γ(X, ⊤)) = 0)
@[simp] theorem frob_apply (x : X) : frob X p h x = x := rfl
@[simp] theorem frob_preimage (U : X.Opens) : frob X p h ⁻¹ᵁ U = U := rfl
theorem frob_app (U : X.Opens) (a : Γ(X, U)) : (frob X p h).app U a = (a ^ p : Γ(X, U)) :=
  congrArg (a ^ ·) (pow_one p)
theorem frob_appTop (a : Γ(X, ⊤)) : (frob X p h).appTop a = a ^ p := frob_app p h ⊤ a
@[reassoc] theorem frob_naturality (f : Y ⟶ X) (hY : (p : Γ(Y, ⊤)) = 0) :
    frob Y p hY ≫ f = f ≫ frob X p h := SS.FrobField.absFrob_nat f p 1 Fact.out hY h
abbrev frobPull : X.Modules ⥤ X.Modules := Scheme.Modules.pullback (frob X p h)
theorem IsVB.frobPull {r : ℕ} (hF : IsVB F r) : IsVB ((frobPull p h).obj F) r := hF.pullback _
def frobPullPullbackIso (f : Y ⟶ X) (hY : (p : Γ(Y, ⊤)) = 0) :
    frobPull p h ⋙ Scheme.Modules.pullback f ≅ Scheme.Modules.pullback f ⋙ frobPull p hY :=
  Scheme.Modules.pullbackComp f _ ≪≫
    Scheme.Modules.pullbackCongr (frob_naturality p h f hY).symm ≪≫
      (Scheme.Modules.pullbackComp _ f).symm
variable {O : Type} [CommRing O] {k : Type} [Field k] [CharP k p] [Algebra k Γ(X, ⊤)]
theorem frob_comp_scal (σ : O →+* k) :
    (frob X p h).appTop.hom.comp (scal X σ) = scal X ((frobenius k p).comp σ) :=
  RingHom.ext fun a => (frob_appTop p h _).trans (map_pow (algebraMap k Γ(X, ⊤)) (σ a) p).symm
theorem ActsThrough.frobPull {ρ : O →+* End F} {σ : O →+* k} (hρ : ActsThrough ρ (scal X σ)) :
    ActsThrough (pullAct ρ (frob X p h)) (scal X ((frobenius k p).comp σ)) :=
  frob_comp_scal p h σ ▸ hρ.pullback _
def frobEigenHom (ρ : O →+* End F) (σ : O →+* k) : (frobPull p h).obj (eigen ρ (scal X σ)) ⟶
    eigen (pullAct ρ (frob X p h)) (scal X ((frobenius k p).comp σ)) :=
  eigenLift ((frobPull p h).map (eigenι ρ (scal X σ))) fun a => by
    rw [act_pullAct, ← Functor.map_comp, eigenι_act, pullback_map_smul, ← frob_comp_scal p h σ]
    rfl
end Frobenius
end GlobalTheory.VB


