-- Prove2me | Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:21:43.613672+00:00
-- url     : https://prove2.me/theorems/4acd96b4-9218-5e4e-87a0-5327f998377c
-- title:
--   Is Affine Open And Is Pushout
-- statement:
--   Definitions and structural lemmas for Is Affine Open And Is Pushout, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAffineOpenAndIsPushout.lean

import Mathlib
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
import Theorems.hex_1c.hex_6f.Thm_GlobalTheory_AbLaw_SecOnR_isScalarTower_of_algebraMap_eq
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_31.hex_96.Thm_GlobalTheory_QCoh_Qcqs_app_res
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_QCoh_isBaseChange_pullbackSections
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
import Theorems.hex_df.hex_46.Thm_GlobalTheory_Segre_IsWideProduct_affine
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_VB_isVB_structureModule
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
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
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
open GlobalTheory.LB (resG_resG resG_self homOfLinear homOfLinear_app)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections appLEAlgebra)
open GlobalTheory.DualPull (adj adj_app pull_ext appLE_resG resG_appLE)
open GlobalTheory.VB
namespace GlobalTheory.Conormal
variable {S S' S'' X X' X'' : Scheme.{0}}
theorem appLE_appLE {f : X'' ⟶ X'} {g : X' ⟶ X} {k : X'' ⟶ X} (w : f ≫ g = k) {U : X.Opens}
    {V : X'.Opens} {W : X''.Opens} (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (e₃ : W ≤ k ⁻¹ᵁ U)
    (a : Γ(X, U)) : f.appLE V W e₂ (g.appLE U V e₁ a) = k.appLE U W e₃ a := by
  subst w
  exact congr($(Scheme.Hom.appLE_comp_appLE f g U V W e₁ e₂) a)
theorem le_preimage_of_comp {f : X'' ⟶ X'} {g : X' ⟶ X} {k : X'' ⟶ X} (w : f ≫ g = k)
    {U : X.Opens} {W : X''.Opens} : W ≤ f ⁻¹ᵁ g ⁻¹ᵁ U ↔ W ≤ k ⁻¹ᵁ U := by
  subst w; rfl
section Def
variable (e : S ⟶ X) {U V V' : S.Opens} {T W W' : X.Opens}
def idealSub : Sub (structureModule X) where
  sec W := (RingHom.ker (e.appLE W (e ⁻¹ᵁ W) le_rfl).hom : Ideal Γ(X, W))
  res_mem {V W} h s hs := by
    revert s
    intro (s : Γ(X, V)) hs
    change e.appLE W _ le_rfl (resG X h s) = 0
    rw [appLE_resG, ← resG_appLE e (e.preimage_mono h) le_rfl,
      show e.appLE V _ le_rfl s = 0 from hs, map_zero]
  mem_of_local {V s} H := by
    choose W hW hx hs using fun x : (e ⁻¹ᵁ V) => H (e x) x.2
    refine LB.fun_ext_of_cover (fun x => e ⁻¹ᵁ W x) (fun x => e.preimage_mono (hW x))
      (fun x hx' => Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx _⟩) fun x => ?_
    rw [map_zero]
    exact (resG_appLE e _ _ _).trans ((appLE_resG e (hW x) le_rfl s).symm.trans (hs x))
abbrev ideal : X.Modules := (idealSub e).toMod
instance isQuasicoherent_ideal [QuasiCompact e] : (ideal e).IsQuasicoherent := by
  have := (isVB_structureModule X).isQuasicoherent
  refine Sub.isQuasicoherent _ fun U hU f (t : Γ(X, U)) ht => ?_
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact S
    (U := e ⁻¹ᵁ U) (e.isCompact_preimage hU.isCompact) (e.appLE U _ le_rfl t)
    (e.appLE U _ le_rfl f) (by
      have hle : S.basicOpen (e.appLE U _ le_rfl f) ≤ e ⁻¹ᵁ X.basicOpen f := by
        rw [Scheme.Hom.appLE_eq_app, e.preimage_basicOpen]
      have := congrArg (resG S hle)
        (show e.appLE _ _ le_rfl (resG X (X.basicOpen_le f) t) = 0 from ht)
      rw [resG_appLE, appLE_resG, map_zero] at this
      exact (resG_appLE e _ _ _).trans this)
  refine ⟨n, ?_⟩
  change e.appLE U _ le_rfl (f ^ n * t) = 0
  rw [map_mul, map_pow, hn]
def conormal : S.Modules := (Scheme.Modules.pullback e).obj (ideal e)
instance isQuasicoherent_conormal [QuasiCompact e] : (conormal e).IsQuasicoherent :=
  QCoh.isQuasicoherent_pullback e (ideal e)
variable {e}
def cls (h : V ≤ e ⁻¹ᵁ W) (f : Γ(X, W)) (hf : e.appLE W _ le_rfl f = 0) : Γ(conormal e, V) :=
  pullbackSections e (ideal e) h ((idealSub e).mkSec (V := W) f hf)
theorem resM_cls (h : V ≤ e ⁻¹ᵁ W) (h' : V' ≤ V) (f : Γ(X, W)) (hf) :
    resM _ h' (cls h f hf) = cls (h'.trans h) f hf :=
  QCoh.res_pullbackSections e (ideal e) h h' _
theorem cls_congr (h : V ≤ e ⁻¹ᵁ W) (h' : V ≤ e ⁻¹ᵁ W') (hT : V ≤ e ⁻¹ᵁ T) (k : T ≤ W)
    (k' : T ≤ W') {f : Γ(X, W)} {f' : Γ(X, W')} (hf hf') (H : resG X k f = resG X k' f') :
    cls h f hf = cls h' f' hf' :=
  (QCoh.pullbackSections_res e (ideal e) hT k _).symm.trans <|
    (congrArg (pullbackSections e (ideal e) hT) ((idealSub e).incl_app_injective T
      ((app_resM _ _ _).trans (H.trans (app_resM (idealSub e).incl k'
        ((idealSub e).mkSec (V := W') f' hf')).symm)))).trans
      (QCoh.pullbackSections_res e (ideal e) hT k' _)
theorem cls_add (h : V ≤ e ⁻¹ᵁ W) (f g : Γ(X, W)) (hf hg hfg) :
    cls h (f + g) hfg = cls h f hf + cls h g hg :=
  letI := QCoh.appLEModule e ((Scheme.Modules.pullback e).obj (ideal e)) h
  (pullbackSections e (ideal e) h).map_add ((idealSub e).mkSec (V := W) f hf)
    ((idealSub e).mkSec (V := W) g hg)
theorem cls_mul (h : V ≤ e ⁻¹ᵁ W) (a f : Γ(X, W)) (hf haf) :
    cls h (a * f) haf = e.appLE W V h a • cls h f hf :=
  QCoh.pullbackSections_smul e (ideal e) h a ((idealSub e).mkSec (V := W) f hf)
theorem cls_zero (h : V ≤ e ⁻¹ᵁ W) {f : Γ(X, W)} (hf) (h0 : f = 0) : cls h f hf = 0 := by
  subst h0
  simpa using cls_mul h 0 0 hf (by simpa using hf)
variable {π : X ⟶ S} (he : e ≫ π = 𝟙 S)
include he
theorem le_preimage_iff : V ≤ e ⁻¹ᵁ π ⁻¹ᵁ U ↔ V ≤ U := le_preimage_of_comp he
theorem appLE_base (h : V ≤ e ⁻¹ᵁ W) (k : W ≤ π ⁻¹ᵁ U) (hV : V ≤ U) (a : Γ(S, U)) :
    e.appLE W V h (π.appLE U W k a) = resG S hV a := appLE_appLE he k h hV a
theorem le_nhd (h : V ≤ e ⁻¹ᵁ W) : V ≤ e ⁻¹ᵁ (W ⊓ π ⁻¹ᵁ e ⁻¹ᵁ W) :=
  le_inf h ((le_preimage_iff he).2 h)
omit he in
variable (e π W) in

def center : Γ(X, W) →+ Γ(X, W ⊓ π ⁻¹ᵁ e ⁻¹ᵁ W) :=
  (resG X inf_le_left).toAddMonoidHom -
    ((π.appLE _ _ inf_le_right).hom.comp (e.appLE W _ le_rfl).hom).toAddMonoidHom
omit he in

theorem center_apply (f : Γ(X, W)) : center e W π f =
    resG X inf_le_left f - π.appLE _ _ inf_le_right (e.appLE W _ le_rfl f) := rfl
theorem appLE_center (f : Γ(X, W)) : e.appLE _ _ le_rfl (center e W π f) = 0 := by
  rw [center_apply, map_sub, appLE_resG, appLE_base he _ _ (e.preimage_mono inf_le_left),
    resG_appLE, sub_self]
def d (h : V ≤ e ⁻¹ᵁ W) : Γ(X, W) →+ Γ(conormal e, V) :=
  AddMonoidHom.mk' (fun f => cls (le_nhd he h) (center e W π f) (appLE_center he f)) fun f g => by
    simp only [map_add]
    exact cls_add _ _ _ _ _ _
theorem d_apply (h : V ≤ e ⁻¹ᵁ W) (f : Γ(X, W)) :
    d he h f = cls (le_nhd he h) (center e W π f) (appLE_center he f) := rfl
theorem d_eq_cls (h : V ≤ e ⁻¹ᵁ W) (f : Γ(X, W)) (hf : e.appLE W _ le_rfl f = 0) :
    d he h f = cls h f hf :=
  cls_congr _ _ (le_nhd he h) le_rfl inf_le_left _ _ (by
    rw [resG_self, center_apply, hf, map_zero, sub_zero])
end Def
variable {π : X ⟶ S} {e : S ⟶ X} {F F' : S.Modules} {U V V' : S.Opens} {W W' : X.Opens}
variable (π e F) in

@[ext] structure Der where

  app {W : X.Opens} {V : S.Opens} (h : V ≤ e ⁻¹ᵁ W) : Γ(X, W) →+ Γ(F, V)

  res_app {W : X.Opens} {V V' : S.Opens} (h : V ≤ e ⁻¹ᵁ W) (h' : V' ≤ V) (f : Γ(X, W)) :
    resM F h' (app h f) = app (h'.trans h) f

  app_res {W W' : X.Opens} {V : S.Opens} (h : V ≤ e ⁻¹ᵁ W') (k : W' ≤ W) (f : Γ(X, W)) :
    app h (resG X k f) = app (h.trans (e.preimage_mono k)) f

  app_mul {W : X.Opens} {V : S.Opens} (h : V ≤ e ⁻¹ᵁ W) (f g : Γ(X, W)) :
    app h (f * g) = e.appLE W V h f • app h g + e.appLE W V h g • app h f

  app_base {W : X.Opens} {V U : S.Opens} (h : V ≤ e ⁻¹ᵁ W) (k : W ≤ π ⁻¹ᵁ U) (a : Γ(S, U)) :
    app h (π.appLE U W k a) = 0
variable (he : e ≫ π = 𝟙 S)
def univ : Der π e (conormal e) where
  app h := d he h
  res_app h h' f := resM_cls _ h' _ _
  app_res {W W' V} h k f := cls_congr _ _ (le_nhd he h) le_rfl
    (inf_le_inf k (π.preimage_mono (e.preimage_mono k))) _ _ (by
      rw [resG_self, center_apply, center_apply, map_sub, resG_resG, resG_resG, resG_appLE,
        appLE_resG, ← resG_appLE e (e.preimage_mono k) le_rfl, appLE_resG])
  app_mul {W V} h f g := by
    have h₁ := cls_mul (le_nhd he h) (resG X inf_le_left f) _ (appLE_center he g)
      (by rw [map_mul, appLE_center he, mul_zero])
    have h₂ := cls_mul (le_nhd he h) (π.appLE _ _ inf_le_right (e.appLE W _ le_rfl g)) _
      (appLE_center he f) (by rw [map_mul, appLE_center he, mul_zero])
    replace h₁ := h₁.trans (congrArg (· • _) (appLE_resG e _ _ f))
    replace h₂ := h₂.trans (congrArg (· • _) ((appLE_base he _ _ h _).trans (resG_appLE e _ _ g)))
    rw [d_apply, d_apply, d_apply, ← h₁, ← h₂, ← cls_add _ _ _ _ _ (by
      rw [map_add, map_mul, map_mul, appLE_center he, appLE_center he]; simp)]
    congr 1
    simp only [center_apply, map_mul]
    ring
  app_base {W V U} h k a := cls_zero _ _ (by
    rw [center_apply, appLE_base he _ _ ((le_preimage_iff he).1 (e.preimage_mono k)), resG_appLE,
      appLE_resG, sub_self])
theorem d_mul (h : V ≤ e ⁻¹ᵁ W) (f g : Γ(X, W)) :
    d he h (f * g) = e.appLE W V h f • d he h g + e.appLE W V h g • d he h f :=
  (univ he).app_mul h f g
theorem d_base (h : V ≤ e ⁻¹ᵁ W) (k : W ≤ π ⁻¹ᵁ U) (a : Γ(S, U)) :
    d he h (π.appLE U W k a) = 0 := (univ he).app_base h k a
theorem hom_ext {φ ψ : conormal e ⟶ F} (H : ∀ (W : X.Opens) (f : Γ(X, W)),
    φ.app _ (d he (le_refl (e ⁻¹ᵁ W)) f) = ψ.app _ (d he le_rfl f)) : φ = ψ :=
  pull_ext e fun W s => by
    have := H W ((idealSub e).incl.app W s)
    rwa [d_eq_cls he _ _ ((idealSub e).incl_app_mem s)] at this
namespace Der
def lift (D : Der π e F) : conormal e ⟶ F :=
  adj e (homOfLinear (F := ideal e) (G := (Scheme.Modules.pushforward e).obj F)
    (fun W =>
      { toFun s := D.app (le_refl (e ⁻¹ᵁ W)) ((idealSub e).incl.app W s)
        map_add' s t := by rw [map_add]; exact map_add _ _ _
        map_smul' a s := by
          refine (D.app_mul _ a ((idealSub e).incl.app W s)).trans ?_
          rw [show e.appLE W _ le_rfl ((idealSub e).incl.app W s) = 0 from
            (idealSub e).incl_app_mem s, zero_smul, add_zero, Scheme.Hom.appLE_eq_app]
          rfl })
    fun {W W'} h s => (D.app_res le_rfl h _).trans (D.res_app le_rfl (e.preimage_mono h) _).symm)
theorem lift_d (D : Der π e F) (h : V ≤ e ⁻¹ᵁ W) (f : Γ(X, W)) :
    D.lift.app V (d he h f) = D.app h f := by
  refine (adj_app e _ _ _).trans ((D.res_app le_rfl _ (center e W π f)).trans ?_)
  rw [center_apply, map_sub, D.app_res, D.app_base, sub_zero]
def comp (D : Der π e F) (φ : F ⟶ F') : Der π e F' where
  app {W V} h := (QCoh.appLinear φ V).toAddMonoidHom.comp (D.app h)
  res_app h h' f := (app_resM φ h' _).symm.trans (congrArg (φ.app _) (D.res_app h h' f))
  app_res h k f := congrArg (φ.app _) (D.app_res h k f)
  app_mul {W V} h f g := (congrArg (QCoh.appLinear φ V) (D.app_mul h f g)).trans (by
    rw [map_add, map_smul, map_smul]; rfl)
  app_base h k a := (congrArg (φ.app _) (D.app_base h k a)).trans (map_zero _)
end Der
variable (F) in

def homEquivDer : (conormal e ⟶ F) ≃ Der π e F where
  toFun := (univ he).comp
  invFun := Der.lift
  left_inv φ := hom_ext he fun _ _ => Der.lift_d he _ _ _
  right_inv D := by
    ext W V h f
    exact D.lift_d he h f
section Map
variable {π' : X' ⟶ S} {e' : S ⟶ X'} {π'' : X'' ⟶ S} {e'' : S ⟶ X''} {φ : X' ⟶ X} {ψ : X'' ⟶ X'}
def Der.pull (D : Der π' e' F) (w : φ ≫ π = π') (we : e' ≫ φ = e) : Der π e F where
  app {W V} h := (D.app ((le_preimage_of_comp we).2 h)).comp
    (φ.appLE W _ le_rfl).hom.toAddMonoidHom
  res_app h h' f := D.res_app _ h' _
  app_res {W W' V} h k f := (congrArg (D.app _) ((appLE_resG φ k _ f).trans
    (resG_appLE φ (φ.preimage_mono k) le_rfl f).symm)).trans (D.app_res _ _ _)
  app_mul {W V} h f g := (congrArg (D.app _) (map_mul (φ.appLE W _ le_rfl).hom f g)).trans
    ((D.app_mul _ _ _).trans (by rw [appLE_appLE we _ _ h, appLE_appLE we _ _ h]; rfl))
  app_base h k a := (congrArg (D.app _) (appLE_appLE w k _
    ((le_preimage_of_comp w).1 (φ.preimage_mono k)) a)).trans (D.app_base _ _ _)
variable (he' : e' ≫ π' = 𝟙 S) (w : φ ≫ π = π') (we : e' ≫ φ = e)
def map : conormal e ⟶ conormal e' := ((univ he').pull w we).lift
end Map
section Base
variable {π' : X' ⟶ S'} {e' : S' ⟶ X'} {φ : X' ⟶ X} {f : S' ⟶ S}
theorem le_of_sq (we : e' ≫ φ = f ≫ e) (h : V ≤ e ⁻¹ᵁ W) {T : S'.Opens} (hT : T ≤ f ⁻¹ᵁ V) :
    T ≤ e' ⁻¹ᵁ φ ⁻¹ᵁ W := (le_preimage_of_comp we).2 (hT.trans (f.preimage_mono h))
def Der.push {F : S'.Modules} (D : Der π' e' F) (w : φ ≫ π = π' ≫ f) (we : e' ≫ φ = f ≫ e) :
    Der π e ((Scheme.Modules.pushforward f).obj F) where
  app {W V} h := (D.app (le_of_sq we h le_rfl)).comp (φ.appLE W _ le_rfl).hom.toAddMonoidHom
  res_app h h' a := D.res_app _ (f.preimage_mono h') _
  app_res {W W' V} h k a := (congrArg (D.app _) ((appLE_resG φ k _ a).trans
    (resG_appLE φ (φ.preimage_mono k) le_rfl a).symm)).trans (D.app_res _ _ _)
  app_mul {W V} h a b := by
    have (c : Γ(X, W)) : e'.appLE _ _ (le_of_sq we h le_rfl) (φ.appLE W _ le_rfl c) =
        f.app V (e.appLE W V h c) := by
      have k : f ⁻¹ᵁ V ≤ (f ≫ e) ⁻¹ᵁ W := f.preimage_mono h
      rw [appLE_appLE we _ _ k, ← Scheme.Hom.appLE_eq_app, appLE_appLE rfl _ _ k]
    have H := D.app_mul (le_of_sq we h le_rfl) (φ.appLE W _ le_rfl a) (φ.appLE W _ le_rfl b)
    rw [this, this, ← map_mul] at H
    exact H
  app_base {W V U} h k a := by
    have k' : φ ⁻¹ᵁ W ≤ (π' ≫ f) ⁻¹ᵁ U := (le_preimage_of_comp w).1 (φ.preimage_mono k)
    have H := D.app_base (le_of_sq we h le_rfl) ((le_preimage_of_comp rfl).2 k')
      (f.appLE U _ le_rfl a)
    rw [appLE_appLE rfl _ _ k', ← appLE_appLE w k le_rfl k'] at H
    exact H
variable (he' : e' ≫ π' = 𝟙 S') (w : φ ≫ π = π' ≫ f) (we : e' ≫ φ = f ≫ e)
def baseMap : (Scheme.Modules.pullback f).obj (conormal e) ⟶ conormal e' :=
  adj f ((univ he').push w we).lift
end Base
variable (π e) in

structure IsChart (U : S.Opens) (W : X.Opens) : Prop where

  affine_base : IsAffineOpen U

  affine : IsAffineOpen W

  le : U ≤ e ⁻¹ᵁ W

  le_base : W ≤ π ⁻¹ᵁ U
namespace IsChart
variable (c : IsChart π e U W)
abbrev algebra : Algebra Γ(S, U) Γ(X, W) := appLEAlgebra π c.le_base
def aug : letI := c.algebra; Γ(X, W) →ₐ[Γ(S, U)] Γ(S, U) :=
  letI := c.algebra
  { __ := (e.appLE W U c.le).hom
    commutes' a := (appLE_base he c.le c.le_base le_rfl a).trans (resG_self _ a) }
theorem aug_eq_zero_iff {a : Γ(X, W)} : c.aug he a = 0 ↔ e.appLE W _ le_rfl a = 0 :=
  ⟨fun h => (resG_appLE e ((le_preimage_iff he).1 (e.preimage_mono c.le_base)) c.le a).symm.trans
      ((congrArg _ h).trans (map_zero _)),
    fun h => (resG_appLE e c.le le_rfl a).symm.trans ((congrArg _ h).trans (map_zero _))⟩
def ofAugCot : letI := c.algebra; AugCot (c.aug he) →ₗ[Γ(S, U)] Γ(conormal e, U) :=
  letI := c.algebra
  AugCot.lift (c.aug he)
    { __ := d he c.le
      map_smul' r a := (d_mul he c.le (π.appLE U W c.le_base r) a).trans (by
        rw [d_base, smul_zero, add_zero, appLE_base he _ _ le_rfl, resG_self]; rfl) }
    (d_mul he c.le)
variable [QuasiCompact e]
theorem ofAugCot_bijective : Function.Bijective (c.ofAugCot he) := by
  letI := c.algebra
  letI := appLEAlgebra e c.le
  letI := QCoh.appLEModule e ((Scheme.Modules.pullback e).obj (ideal e)) c.le
  haveI := QCoh.appLE_isScalarTower e ((Scheme.Modules.pullback e).obj (ideal e)) c.le
  haveI := AugCot.isScalarTower_of_algebraMap_eq (c.aug he) fun _ => rfl
  have hb := QCoh.isBaseChange_pullbackSections e (ideal e) c.affine_base c.affine c.le
  let g : Γ(ideal e, W) →ₗ[Γ(X, W)] AugCot (c.aug he) := (RingHom.ker (c.aug he)).toCotangent ∘ₗ
    (QCoh.appLinear (idealSub e).incl W).codRestrict (RingHom.ker (c.aug he)) fun s =>
      (c.aug_eq_zero_iff he).2 ((idealSub e).incl_app_mem s)
  have key (x : RingHom.ker (c.aug he)) : c.ofAugCot he ((RingHom.ker (c.aug he)).toCotangent x) =
      cls c.le x ((c.aug_eq_zero_iff he).1 x.2) := d_eq_cls he _ _ _
  refine Function.bijective_iff_has_inverse.2 ⟨hb.lift g, fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := (RingHom.ker (c.aug he)).toCotangent_surjective x
    rw [key]
    exact hb.lift_eq g _
  · refine hb.inductionOn y (fun y => c.ofAugCot he (hb.lift g y) = y) (by rw [map_zero, map_zero]; rfl) (fun s => ?_)
      (fun r y hy => ?_) fun y z hy hz => ?_
    · rw [hb.lift_eq]
      exact key _
    · rw [map_smul, map_smul, hy]
      rfl
    · rw [map_add, map_add, hy, hz]
      rfl
def augCotEquiv : letI := c.algebra; AugCot (c.aug he) ≃ₗ[Γ(S, U)] Γ(conormal e, U) :=
  letI := c.algebra
  LinearEquiv.ofBijective _ (c.ofAugCot_bijective he)
open scoped TensorProduct in

def kaehlerEquiv : letI := c.algebra; letI := appLEAlgebra e c.le
    Γ(conormal e, U) ≃ₗ[Γ(S, U)] Γ(S, U) ⊗[Γ(X, W)] Ω[Γ(X, W)⁄Γ(S, U)] :=
  letI := c.algebra
  letI := appLEAlgebra e c.le
  (c.augCotEquiv he).symm ≪≫ₗ AugCot.kaehlerEquiv (c.aug he) fun _ => rfl
end IsChart
end GlobalTheory.Conormal


