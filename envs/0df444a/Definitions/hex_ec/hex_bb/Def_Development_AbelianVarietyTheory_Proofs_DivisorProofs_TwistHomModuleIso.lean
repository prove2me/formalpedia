-- Prove2me | Definitions.hex_ec.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistHomModuleIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistHomModuleIso
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:26:45.422745+00:00
-- url     : https://prove2.me/theorems/ecbb4963-65b5-57b9-8e49-101940b5e1b2
-- title:
--   Twist Hom Module Iso
-- statement:
--   Definitions and structural lemmas for Twist Hom Module Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistHomModuleIso.lean

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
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
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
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
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwistHomMod
open GlobalTheory.LB (resG_resG resG_self isoOfLinear)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul coord mkSec coord_mkSec coord_add coord_smul
  coord_resM coord_rel coord_mem)
variable {Y : Scheme.{0}} (F G : Y.Modules) (M : LB Y)
theorem homApp_coord_rel {V : Y.Opens} (φ : Γ(twist (homMod F G) M, V)) (i j : M.ι)
    {W : Y.Opens} (hi : W ≤ V ⊓ M.U i) (hj : W ≤ V ⊓ M.U j) (hij : W ≤ M.U i ⊓ M.U j)
    (t : Γ(F, W)) :
    homApp (coord φ i) hi t = resG Y hij (M.g i j : Γ(Y, M.U i ⊓ M.U j)) • homApp (coord φ j) hj t := by
  have := congrArg (fun ψ => homApp ψ (le_refl W) t) (coord_rel φ i j hi hj hij)
  simpa only [homApp_res, homApp_smul, resG_self, LinearMap.smul_apply] using this
def fwdSec {V : Y.Opens} (φ : Γ(twist (homMod F G) M, V)) {T : Y.Opens} (hT : T ≤ V) :
    Γ(F, T) →ₗ[Γ(Y, T)] Γ(twist G M, T) where
  toFun s := mkSec (fun i => homApp (coord φ i) (inf_le_inf_right _ hT) (resM F inf_le_left s))
    fun i j => by
      simp only [← homApp_resM, resM_resM]
      exact homApp_coord_rel F G M φ i j _ _ _ _
  map_add' s t := Twist.sec_ext fun i => by
    change homApp (coord φ i) _ (resM F _ (s + t)) = _
    simp only [map_add]; rfl
  map_smul' a s := Twist.sec_ext fun i => by
    change homApp (coord φ i) _ (resM F _ (a • s)) = _
    simp only [coord_smul, resM_smul, map_smul, RingHom.id_apply]; rfl
def fwd (V : Y.Opens) : Γ(twist (homMod F G) M, V) →ₗ[Γ(Y, V)] Γ(homMod F (twist G M), V) where
  toFun φ := homMk (fun T hT => fwdSec F G M φ hT) fun T T' h h' s => Twist.sec_ext fun i => by
    change homApp (coord φ i) _ (resM F _ (resM F h' s)) =
      resM G _ (homApp (coord φ i) _ (resM F _ s))
    rw [← homApp_resM, resM_resM, resM_resM]
  map_add' φ ψ := VB.hom_ext fun T hT s => Twist.sec_ext fun i => rfl
  map_smul' a φ := VB.hom_ext fun T hT s => Twist.sec_ext fun i => by
    simp only [fwdSec, homApp_homMk, homApp_smul, LinearMap.coe_mk, AddHom.coe_mk, coord_mkSec,
      coord_smul, LinearMap.smul_apply, resG_resG, RingHom.id_apply]; rfl
def bwdSec {V : Y.Opens} (ψ : Γ(homMod F (twist G M), V)) (i : M.ι) {T : Y.Opens}
    (h : T ≤ V ⊓ M.U i) : Γ(F, T) →ₗ[Γ(Y, T)] Γ(G, T) where
  toFun s := resM G (le_inf le_rfl (h.trans inf_le_right) : T ≤ T ⊓ M.U i)
    (coord (homApp ψ (h.trans inf_le_left) s) i)
  map_add' s t := by simp only [map_add, coord_add]
  map_smul' a s := by
    simp only [map_smul, coord_smul, resM_smul, resG_resG, resG_self, RingHom.id_apply]
def bwd (V : Y.Opens) : Γ(homMod F (twist G M), V) →ₗ[Γ(Y, V)] Γ(twist (homMod F G) M, V) where
  toFun ψ := mkSec (fun i => homMk (fun T h => bwdSec F G M ψ i h) fun T T' h h' s => by
      simp only [bwdSec, LinearMap.coe_mk, AddHom.coe_mk]
      rw [homApp_resM ψ (h.trans inf_le_left) h' s, coord_resM, resM_resM, resM_resM])
    fun i j => VB.hom_ext fun W h s => by
      simp only [homApp_res, homApp_smul, homApp_homMk, LinearMap.smul_apply, bwdSec,
        LinearMap.coe_mk, AddHom.coe_mk, resG_resG]
      exact coord_rel _ i j _ _ _
  map_add' ψ ψ' := Twist.sec_ext fun i => VB.hom_ext fun W h s => by
    simp only [bwdSec, coord_mkSec, coord_add, homApp_add, homApp_homMk, LinearMap.add_apply,
      LinearMap.coe_mk, AddHom.coe_mk, map_add]
  map_smul' a ψ := Twist.sec_ext fun i => VB.hom_ext fun W h s => by
    simp only [bwdSec, coord_mkSec, coord_smul, homApp_smul, homApp_homMk, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, resM_smul, resG_resG, RingHom.id_apply]
def secEquiv (V : Y.Opens) : Γ(twist (homMod F G) M, V) ≃ₗ[Γ(Y, V)] Γ(homMod F (twist G M), V) :=
  { fwd F G M V with
    invFun := bwd F G M V
    left_inv := fun φ => Twist.sec_ext fun i => VB.hom_ext fun W h s => by
      change resM G _ (homApp (coord φ i) _ (resM F _ s)) = _
      rw [← homApp_resM, resM_resM, resM_self]
    right_inv := fun ψ => VB.hom_ext fun T hT s => Twist.sec_ext fun i => by
      change resM G _ (coord (homApp ψ _ (resM F _ s)) i) = _
      rw [homApp_resM ψ hT inf_le_left s, coord_resM, resM_resM, resM_self] }
def iso : twist (homMod F G) M ≅ homMod F (twist G M) :=
  isoOfLinear (secEquiv F G M) fun {V W} h φ => VB.hom_ext fun T hT s => Twist.sec_ext fun i => rfl
end GlobalTheory.TwistHomMod


