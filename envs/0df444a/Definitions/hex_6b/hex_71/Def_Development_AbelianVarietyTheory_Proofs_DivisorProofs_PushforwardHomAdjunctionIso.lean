-- Prove2me | Definitions.hex_6b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIso
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:13:53.52263+00:00
-- url     : https://prove2.me/theorems/6b714081-a6c8-5d29-89b1-aa7ef893aab1
-- title:
--   Pushforward Hom Adjunction Iso
-- statement:
--   Definitions and structural lemmas for Pushforward Hom Adjunction Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PushforwardHomAdjunctionIso.lean

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_QCoh_pullbackSections_res
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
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
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_b6.hex_26.Thm_GlobalTheory_Twist_isIso_of_bijective
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory.LB (resG_resG resG_self homOfLinear)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.DualPull (cutO cutO_le cutO_le' le_cutO cutO_mono cutO_le_inf adj adj_app pull_ext)
namespace GlobalTheory.HomPull
variable {X Y : Scheme.{0}}
def cutN (N : Y.Modules) (T : Y.Opens) : Y.Modules :=
  (Scheme.Modules.pushforward T.ι).obj (N.restrict T.ι)
def cutNEquiv (N : Y.Modules) (T S : Y.Opens) : Γ(cutN N T, S) ≃+ Γ(N, cutO T S) := AddEquiv.refl _
theorem cutNEquiv_smul (N : Y.Modules) (T S : Y.Opens) (a : Γ(Y, S)) (s : Γ(cutN N T, S)) :
    cutNEquiv N T S (a • s) = resG Y (cutO_le T S) a • cutNEquiv N T S s :=
  congrArg (· • cutNEquiv N T S s) congr($(T.ι.app_appIso_inv S) a)
theorem cutNEquiv_res (N : Y.Modules) (T : Y.Opens) {S S' : Y.Opens} (h : S' ≤ S)
    (s : Γ(cutN N T, S)) :
    cutNEquiv N T S' (resM (cutN N T) h s) = resM N (cutO_mono T h) (cutNEquiv N T S s) := rfl
variable {P N : Y.Modules} {T : Y.Opens}
def toCutN (l : Γ(homMod P N, T)) : P ⟶ cutN N T :=
  homOfLinear (fun S =>
    { toFun s := (cutNEquiv N T S).symm (homApp l (cutO_le' T S) (resM P (cutO_le T S) s))
      map_add' s t := by simp only [map_add]
      map_smul' a s := (cutNEquiv N T S).injective (by
        rw [RingHom.id_apply, cutNEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
          resM_smul, map_smul]) })
    fun {S S'} h s => (cutNEquiv N T S').injective (by
      change homApp l _ (resM P _ (resM P h s)) = resM N (cutO_mono T h) (homApp l _ (resM P _ s))
      rw [← homApp_resM, resM_resM, resM_resM])
theorem toCutN_app (l : Γ(homMod P N, T)) (S : Y.Opens) (s : Γ(P, S)) :
    cutNEquiv N T S ((toCutN l).app S s) = homApp l (cutO_le' T S) (resM P (cutO_le T S) s) := rfl
theorem toCutN_injective {l l' : Γ(homMod P N, T)} (h : toCutN l = toCutN l') : l = l' :=
  hom_ext fun S hS s => by
    have := congrArg (resM N (le_cutO hS le_rfl))
      ((toCutN_app l S s).symm.trans (h ▸ toCutN_app l' S s))
    rwa [← homApp_resM, ← homApp_resM, resM_resM, resM_self] at this
def ofCutN (φ : P ⟶ cutN N T) : Γ(homMod P N, T) :=
  homMk (fun S h =>
    { toFun s := resM N (le_cutO h le_rfl) (cutNEquiv N T S (φ.app S s))
      map_add' s t := by simp only [map_add]
      map_smul' a s := by
        rw [Scheme.Modules.Hom.app_smul, cutNEquiv_smul, resM_smul, resG_resG, resG_self]; rfl })
    fun S S' h h' s => by
      change resM N _ (cutNEquiv N T S' (φ.app S' (resM P h' s))) = resM N h' (resM N _ _)
      rw [app_resM, cutNEquiv_res, resM_resM, resM_resM]
theorem homApp_ofCutN (φ : P ⟶ cutN N T) {S : Y.Opens} (h : S ≤ T) (s : Γ(P, S)) :
    homApp (ofCutN φ) h s = resM N (le_cutO h le_rfl) (cutNEquiv N T S (φ.app S s)) := rfl
variable (f : Y ⟶ X) {F : X.Modules} {V : X.Opens}
theorem hom_pull_ext (e : T ≤ f ⁻¹ᵁ V)
    {l l' : Γ(homMod ((Scheme.Modules.pullback f).obj F) N, T)}
    (h : ∀ (W : X.Opens) (_ : W ≤ V) (S : Y.Opens) (hS : S ≤ T) (e' : S ≤ f ⁻¹ᵁ W) (s : Γ(F, W)),
      homApp l hS (pullbackSections f F e' s) = homApp l' hS (pullbackSections f F e' s)) :
    l = l' := by
  refine toCutN_injective (pull_ext f fun W s => (cutNEquiv N T _).injective ?_)
  have e' : cutO T (f ⁻¹ᵁ W) ≤ f ⁻¹ᵁ (W ⊓ V) :=
    le_inf (cutO_le T (f ⁻¹ᵁ W)) ((cutO_le' T (f ⁻¹ᵁ W)).trans e)
  have : resM _ (cutO_le T (f ⁻¹ᵁ W)) (pullbackSections f F (le_refl (f ⁻¹ᵁ W)) s) =
      pullbackSections f F e' (resM F inf_le_left s) :=
    (QCoh.res_pullbackSections f F _ _ _).trans (QCoh.pullbackSections_res f F e' _ _).symm
  rw [toCutN_app, toCutN_app, this]
  exact h _ inf_le_right _ _ _ _
end GlobalTheory.HomPull
namespace GlobalTheory.HomPull
variable {X Y : Scheme.{0}} (ρ : Y ⟶ X) (F : X.Modules) (N : Y.Modules)
theorem app_resG {W W' : X.Opens} (h : W' ≤ W) (a : Γ(X, W)) :
    ρ.app W' (resG X h a) = resG Y (ρ.preimage_mono h) (ρ.app W a) :=
  congr($(ρ.naturality (homOfLE h).op) a)
theorem appLE_self (W : X.Opens) (a : Γ(X, W)) : ρ.appLE W (ρ ⁻¹ᵁ W) le_rfl a = ρ.app W a :=
  by rw [Scheme.Hom.app_eq_appLE]
variable {F N} in

def fwdSec {V : X.Opens} (φ : Γ(homMod ((Scheme.Modules.pullback ρ).obj F) N, ρ ⁻¹ᵁ V)) :
    Γ(homMod F ((Scheme.Modules.pushforward ρ).obj N), V) :=
  homMk (fun V' h =>
    { toFun s := homApp φ (ρ.preimage_mono h) (pullbackSections ρ F le_rfl s)
      map_add' s t := (congrArg _ (map_add _ s t)).trans (map_add _ _ _)
      map_smul' a s := by
        rw [QCoh.pullbackSections_smul, map_smul, appLE_self]
        rfl })
    fun V' V'' h h' s => by
      change homApp φ _ (pullbackSections ρ F le_rfl (resM F h' s)) =
        resM N (ρ.preimage_mono h') (homApp φ _ (pullbackSections ρ F le_rfl s))
      rw [← homApp_resM, QCoh.pullbackSections_res]
      exact congrArg _ (QCoh.res_pullbackSections ρ F _ _ _).symm
theorem homApp_fwdSec {V : X.Opens} (φ : Γ(homMod ((Scheme.Modules.pullback ρ).obj F) N, ρ ⁻¹ᵁ V))
    {V' : X.Opens} (h : V' ≤ V) (s : Γ(F, V')) :
    homApp (fwdSec ρ φ) h s = homApp φ (ρ.preimage_mono h) (pullbackSections ρ F le_rfl s) := rfl
def fwdHom : (Scheme.Modules.pushforward ρ).obj (homMod ((Scheme.Modules.pullback ρ).obj F) N) ⟶
    homMod F ((Scheme.Modules.pushforward ρ).obj N) :=
  homOfLinear (fun V =>
    { toFun φ := fwdSec ρ φ
      map_add' φ φ' := hom_ext fun _ _ _ => rfl
      map_smul' a φ := hom_ext fun V' h s => by
        show homApp (ρ.app V a • (show Γ(homMod ((Scheme.Modules.pullback ρ).obj F) N, ρ ⁻¹ᵁ V) from φ))
          (ρ.preimage_mono h) _ = _
        rw [homApp_smul, RingHom.id_apply, homApp_smul]
        exact congrArg (fun b => b • homApp φ (ρ.preimage_mono h) (pullbackSections ρ F le_rfl s))
          (app_resG ρ h a).symm })
    fun _ _ => hom_ext fun _ _ _ => rfl
theorem fwdSec_injective (V : X.Opens) :
    Function.Injective (fwdSec ρ (F := F) (N := N) (V := V)) := fun φ φ' e =>
  hom_pull_ext ρ le_rfl fun W hW S hS e' s => by
    have := congrArg (resM N e') (congr(homApp $e hW s))
    rw [homApp_fwdSec, homApp_fwdSec, ← homApp_resM, ← homApp_resM] at this
    exact (congrArg (homApp φ hS) (QCoh.res_pullbackSections ρ F le_rfl e' s)).symm.trans
      (this.trans (congrArg (homApp φ' hS) (QCoh.res_pullbackSections ρ F le_rfl e' s)))
end GlobalTheory.HomPull
namespace GlobalTheory.HomPull
variable {X Y : Scheme.{0}} (ρ : Y ⟶ X) (F : X.Modules) (N : Y.Modules)
variable {F N} in

def pushVal {V W : X.Opens} (ψ : Γ(homMod F ((Scheme.Modules.pushforward ρ).obj N), V))
    (h : W ≤ V) (s : Γ(F, W)) : Γ(N, ρ ⁻¹ᵁ W) :=
  homApp ψ h s
variable {F N}
theorem pushVal_add {V W : X.Opens} (ψ : Γ(homMod F ((Scheme.Modules.pushforward ρ).obj N), V))
    (h : W ≤ V) (s t : Γ(F, W)) : pushVal ρ ψ h (s + t) = pushVal ρ ψ h s + pushVal ρ ψ h t :=
  map_add (homApp ψ h) s t
theorem pushVal_smul {V W : X.Opens} (ψ : Γ(homMod F ((Scheme.Modules.pushforward ρ).obj N), V))
    (h : W ≤ V) (a : Γ(X, W)) (s : Γ(F, W)) :
    pushVal ρ ψ h (a • s) = ρ.app W a • pushVal ρ ψ h s :=
  map_smul (homApp ψ h) a s
theorem pushVal_res {V W T : X.Opens} (ψ : Γ(homMod F ((Scheme.Modules.pushforward ρ).obj N), V))
    (h : W ≤ V) (h' : T ≤ W) (s : Γ(F, W)) :
    pushVal ρ ψ (h'.trans h) (resM F h' s) = resM N (ρ.preimage_mono h') (pushVal ρ ψ h s) :=
  homApp_resM ψ h h' s
def backPush {V : X.Opens} (ψ : Γ(homMod F ((Scheme.Modules.pushforward ρ).obj N), V)) :
    F ⟶ (Scheme.Modules.pushforward ρ).obj (cutN N (ρ ⁻¹ᵁ V)) :=
  homOfLinear (fun W =>
    { toFun s := (cutNEquiv N (ρ ⁻¹ᵁ V) (ρ ⁻¹ᵁ W)).symm
        (resM N (cutO_le_inf ρ V W) (pushVal ρ ψ inf_le_right (resM F inf_le_left s)))
      map_add' s t := by rw [map_add, pushVal_add, map_add, map_add] <;> rfl
      map_smul' a s := (cutNEquiv N (ρ ⁻¹ᵁ V) (ρ ⁻¹ᵁ W)).injective (by
        refine Eq.trans ?_ (cutNEquiv_smul _ _ _ (ρ.app W a) _).symm
        rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, resM_smul, pushVal_smul,
          resM_smul, app_resG, resG_resG] <;> rfl) })
    fun {W W'} h s => (cutNEquiv N (ρ ⁻¹ᵁ V) (ρ ⁻¹ᵁ W')).injective (by
      change resM N (cutO_le_inf ρ V W')
          (pushVal ρ ψ inf_le_right (resM F inf_le_left (resM F h s))) =
        resM N (cutO_mono _ (ρ.preimage_mono h))
          (resM N (cutO_le_inf ρ V W) (pushVal ρ ψ inf_le_right (resM F inf_le_left s)))
      rw [resM_resM (F := F), resM_resM (F := N),
        ← resM_resM (F := F) inf_le_left (inf_le_inf_right V h), pushVal_res, resM_resM (F := N)])
theorem fwdSec_surjective (V : X.Opens) :
    Function.Surjective (fwdSec ρ (F := F) (N := N) (V := V)) := fun ψ =>
  ⟨ofCutN (adj ρ (backPush ρ ψ)), hom_ext fun W h s => by
    rw [homApp_fwdSec, homApp_ofCutN, adj_app]
    change resM N _ (resM N (cutO_mono _ le_rfl) (resM N (cutO_le_inf ρ V W)
      (pushVal ρ ψ inf_le_right (resM F inf_le_left s)))) = pushVal ρ ψ h s
    rw [resM_resM (F := N), resM_resM (F := N)]
    have := pushVal_res ρ ψ inf_le_right (le_inf le_rfl h : W ≤ W ⊓ V) (resM F inf_le_left s)
    rw [resM_resM (F := F), resM_self] at this
    exact this.symm⟩
variable (F N) in
instance isIso_fwdHom : IsIso (fwdHom ρ F N) :=
  Twist.isIso_of_bijective _ fun V => ⟨fwdSec_injective ρ F N V, fwdSec_surjective ρ V⟩
end GlobalTheory.HomPull
namespace GlobalTheory.HomPull
variable {X Y : Scheme.{0}} (ρ : Y ⟶ X) (F : X.Modules) (N : Y.Modules)
def pushHomIso : (Scheme.Modules.pushforward ρ).obj (homMod ((Scheme.Modules.pullback ρ).obj F) N) ≅
    homMod F ((Scheme.Modules.pushforward ρ).obj N) :=
  asIso (fwdHom ρ F N)
end GlobalTheory.HomPull


