-- Prove2me | Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T08:11:58.026362+00:00
-- url     : https://prove2.me/theorems/e8d685b5-608d-55ca-a408-a1757c573111
-- title:
--   To Bidual Naturality Dual Sheaf Transpose
-- statement:
--   Definitions and structural lemmas for To Bidual Naturality Dual Sheaf Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToBidualNaturalityDualSheafTranspose.lean

import Mathlib
import Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_8f.hex_f7.Thm_GlobalTheory_QCoh_epi_iff_stalkLinear_surjective
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_e0.hex_92.Thm_GlobalTheory_QCoh_mono_iff_stalkLinear_injective
import Theorems.hex_1d.hex_ad.Thm_GlobalTheory_QCoh_mono_of_locally_app_injective
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_da.hex_5a.Thm_GlobalTheory_QCoh_stalkLinear_surjective
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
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
import Theorems.hex_52.hex_d5.Thm_GlobalTheory_VB_IsFrame_coe_basis
import Theorems.hex_dc.hex_47.Thm_GlobalTheory_VB_IsFrame_comp_equiv
import Theorems.hex_f4.hex_be.Thm_GlobalTheory_VB_IsFrame_repr_resM
import Theorems.hex_bd.hex_21.Thm_GlobalTheory_VB_isFrame_chartSec
import Theorems.hex_be.hex_dc.Thm_GlobalTheory_VB_isFrame_freeFrame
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
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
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
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {ι : Type} [Fintype ι]
variable (F G V) in

def homGroup :
    AddSubgroup (∀ W : {W : X.Opens // W ≤ V}, Γ(F, W.1) →ₗ[Γ(X, W.1)] Γ(G, W.1)) where
  carrier := {φ | ∀ (W W' : X.Opens) (h : W ≤ V) (h' : W' ≤ W) (s : Γ(F, W)),
    φ ⟨W', h'.trans h⟩ (resM F h' s) = resM G h' (φ ⟨W, h⟩ s)}
  add_mem' := fun {φ ψ} hφ hψ W W' h h' s => by
    simp only [Pi.add_apply, LinearMap.add_apply, map_add, hφ W W' h h', hψ W W' h h']
  zero_mem' := fun W W' h h' s => by simp only [Pi.zero_apply, LinearMap.zero_apply, map_zero]
  neg_mem' := fun {φ} hφ W W' h h' s => by
    simp only [Pi.neg_apply, LinearMap.neg_apply, map_neg, hφ W W' h h']
instance homGroupModule : Module Γ(X, V) (homGroup F G V) where
  smul a φ := ⟨fun W => resG X W.2 a • φ.1 W, fun W W' h h' s => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, φ.2 W W' h h', resM_smul, resG_resG]⟩
  one_smul φ := Subtype.ext <| funext fun ⟨W, h⟩ => by
    change resG X h 1 • φ.1 ⟨W, h⟩ = _
    rw [map_one, one_smul]
  mul_smul a b φ := Subtype.ext <| funext fun ⟨W, h⟩ => by
    change resG X h (a * b) • φ.1 ⟨W, h⟩ = resG X h a • resG X h b • φ.1 ⟨W, h⟩
    rw [map_mul, mul_smul]
  smul_zero a := Subtype.ext <| funext fun ⟨W, h⟩ => smul_zero (resG X h a)
  smul_add a φ ψ := Subtype.ext <| funext fun ⟨W, h⟩ => smul_add (resG X h a) _ _
  add_smul a b φ := Subtype.ext <| funext fun ⟨W, h⟩ => by
    change resG X h (a + b) • φ.1 ⟨W, h⟩ = resG X h a • φ.1 ⟨W, h⟩ + resG X h b • φ.1 ⟨W, h⟩
    rw [map_add, add_smul]
  zero_smul φ := Subtype.ext <| funext fun ⟨W, h⟩ => by
    change resG X h 0 • φ.1 ⟨W, h⟩ = 0
    rw [map_zero, zero_smul]
variable (F G) in

def homRes (h : W ≤ V) : homGroup F G V →+ homGroup F G W where
  toFun φ := ⟨fun T => φ.1 ⟨T.1, T.2.trans h⟩, fun T T' hT h' s => φ.2 T T' (hT.trans h) h' s⟩
  map_zero' := rfl
  map_add' _ _ := rfl
variable (F G) in

def homPresheaf : TopCat.Presheaf Ab.{0} X where
  obj V := AddCommGrpCat.of (homGroup F G V.unop)
  map f := AddCommGrpCat.ofHom (homRes F G (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl
variable (F G) in

theorem isSheaf_homPresheaf : (homPresheaf F G).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let φ : ∀ i, homGroup F G (U i) := fun i => sf i
  have hc : ∀ (i j : ι) (T : X.Opens) (hi : T ≤ U i) (hj : T ≤ U j),
      (φ i).1 ⟨T, hi⟩ = (φ j).1 ⟨T, hj⟩ := fun i j T hi hj =>
    congrArg (fun χ : homGroup F G (U i ⊓ U j) => χ.1 ⟨T, le_inf hi hj⟩) (hsf i j)
  have hcov : ∀ W : X.Opens, W ≤ iSup U → W ≤ ⨆ i, W ⊓ U i := fun W hW => by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl hW
  have hex : ∀ (W : X.Opens) (hW : W ≤ iSup U) (s : Γ(F, W)), ∃ g : Γ(G, W),
      ∀ i, resM G (inf_le_left : W ⊓ U i ≤ W) g =
        (φ i).1 ⟨W ⊓ U i, inf_le_right⟩ (resM F (inf_le_left : W ⊓ U i ≤ W) s) := by
    intro W hW s
    have ht : ∀ (k : ι) (T : X.Opens) (hT : T ≤ W ⊓ U k),
        resM G hT ((φ k).1 ⟨W ⊓ U k, inf_le_right⟩ (resM F (inf_le_left : W ⊓ U k ≤ W) s)) =
          (φ k).1 ⟨T, hT.trans inf_le_right⟩ (resM F (hT.trans inf_le_left) s) := by
      intro k T hT
      rw [← (φ k).2 (W ⊓ U k) T inf_le_right hT, resM_resM]
    obtain ⟨g, hg⟩ := exists_sec_of_cover (F := G) (fun i => W ⊓ U i) (fun i => inf_le_left) (hcov W hW)
      (fun k => (φ k).1 ⟨W ⊓ U k, inf_le_right⟩ (resM F (inf_le_left : W ⊓ U k ≤ W) s))
      (fun k l => by
        try dsimp only
        rw [ht, ht]
        exact LinearMap.congr_fun (hc k l _ _ _) _)
    exact ⟨g, hg⟩
  choose g hg using hex
  have key : ∀ (W : X.Opens) (hW : W ≤ iSup U) (s : Γ(F, W)) (i : ι) (T : X.Opens) (hT : T ≤ W)
      (hTi : T ≤ U i), resM G hT (g W hW s) = (φ i).1 ⟨T, hTi⟩ (resM F hT s) := by
    intro W hW s i T hT hTi
    have h1 : T ≤ W ⊓ U i := le_inf hT hTi
    calc resM G hT (g W hW s)
        = resM G h1 (resM G (inf_le_left : W ⊓ U i ≤ W) (g W hW s)) := (resM_resM _ _ _).symm
      _ = resM G h1 ((φ i).1 ⟨W ⊓ U i, inf_le_right⟩ (resM F (inf_le_left : W ⊓ U i ≤ W) s)) := by
          rw [hg W hW s i]
      _ = (φ i).1 ⟨T, h1.trans inf_le_right⟩ (resM F h1 (resM F (inf_le_left : W ⊓ U i ≤ W) s)) :=
          ((φ i).2 _ _ _ _ _).symm
      _ = (φ i).1 ⟨T, hTi⟩ (resM F hT s) := by rw [resM_resM]
  have gcomp : ∀ (W W' : X.Opens) (h : W ≤ iSup U) (h' : W' ≤ W) (s : Γ(F, W)),
      g W' (h'.trans h) (resM F h' s) = resM G h' (g W h s) := by
    intro W W' h h' s
    refine sec_ext_of_cover (fun i => W' ⊓ U i) (fun i => inf_le_left) (hcov W' (h'.trans h)) fun i => ?_
    simp only [resM_resM]
    rw [key W' (h'.trans h) (resM F h' s) i (W' ⊓ U i) inf_le_left inf_le_right,
      key W h s i (W' ⊓ U i) (inf_le_left.trans h') inf_le_right, resM_resM]
  have gadd : ∀ (W : X.Opens) (hW : W ≤ iSup U) (s s' : Γ(F, W)),
      g W hW (s + s') = g W hW s + g W hW s' := by
    intro W hW s s'
    refine sec_ext_of_cover (fun i => W ⊓ U i) (fun i => inf_le_left) (hcov W hW) fun i => ?_
    rw [map_add, key W hW (s + s') i (W ⊓ U i) inf_le_left inf_le_right,
      key W hW s i (W ⊓ U i) inf_le_left inf_le_right, key W hW s' i (W ⊓ U i) inf_le_left inf_le_right,
      map_add, map_add]
  have gsmul : ∀ (W : X.Opens) (hW : W ≤ iSup U) (a : Γ(X, W)) (s : Γ(F, W)),
      g W hW (a • s) = a • g W hW s := by
    intro W hW a s
    refine sec_ext_of_cover (fun i => W ⊓ U i) (fun i => inf_le_left) (hcov W hW) fun i => ?_
    rw [resM_smul, key W hW (a • s) i (W ⊓ U i) inf_le_left inf_le_right,
      key W hW s i (W ⊓ U i) inf_le_left inf_le_right, resM_smul, map_smul]
  let ψ : homGroup F G (iSup U) := ⟨fun W =>
    { toFun := g W.1 W.2
      map_add' := gadd W.1 W.2
      map_smul' := gsmul W.1 W.2 }, fun W W' h h' s => gcomp W W' h h' s⟩
  refine ⟨ψ, fun i => ?_, fun ψ' hψ' => ?_⟩
  · change @Eq ↥(homGroup F G (U i)) (homRes F G (le_iSup U i) ψ) (φ i)
    refine Subtype.ext (funext fun T => LinearMap.ext fun s => ?_)
    have := key T.1 (T.2.trans (le_iSup U i)) s i T.1 le_rfl T.2
    rw [resM_self, resM_self] at this
    exact this
  · change homGroup F G (iSup U) at ψ'
    change @Eq ↥(homGroup F G (iSup U)) ψ' ψ
    refine Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)
    refine sec_ext_of_cover (fun i => W.1 ⊓ U i) (fun i => inf_le_left) (hcov W.1 W.2) fun i => ?_
    have h1 := ψ'.2 W.1 (W.1 ⊓ U i) W.2 inf_le_left s
    have h2 : ψ'.1 ⟨W.1 ⊓ U i, inf_le_left.trans W.2⟩ (resM F (inf_le_left : W.1 ⊓ U i ≤ W.1) s) =
        (φ i).1 ⟨W.1 ⊓ U i, inf_le_right⟩ (resM F (inf_le_left : W.1 ⊓ U i ≤ W.1) s) :=
      congrArg (fun χ : homGroup F G (U i) =>
        χ.1 ⟨W.1 ⊓ U i, inf_le_right⟩ (resM F (inf_le_left : W.1 ⊓ U i ≤ W.1) s)) (hψ' i)
    rw [← h1, h2]
    exact (key W.1 W.2 s i _ inf_le_left inf_le_right).symm
variable (F G) in

def homMod : X.Modules :=
  letI : ∀ V, Module (X.ringCatSheaf.obj.obj V) ((homPresheaf F G).obj V) :=
    fun V => homGroupModule (V := V.unop)
  { val := PresheafOfModules.ofPresheaf (homPresheaf F G) fun _ _ f r φ =>
      Subtype.ext (funext fun T =>
        congrArg (· • φ.1 ⟨T.1, T.2.trans (leOfHom f.unop)⟩)
          (resG_resG (leOfHom f.unop) T.2 r).symm)
    isSheaf := isSheaf_homPresheaf F G }
def homApp (φ : Γ(homMod F G, V)) (h : W ≤ V) : Γ(F, W) →ₗ[Γ(X, W)] Γ(G, W) :=
  (show homGroup F G V from φ).1 ⟨W, h⟩
theorem homApp_resM (φ : Γ(homMod F G, V)) (h : W ≤ V) {T : X.Opens} (h' : T ≤ W) (s : Γ(F, W)) :
    homApp φ (h'.trans h) (resM F h' s) = resM G h' (homApp φ h s) := by
  exact (show homGroup F G V from φ).2 W T h h' s
def homMk (φ : ∀ W : X.Opens, W ≤ V → (Γ(F, W) →ₗ[Γ(X, W)] Γ(G, W)))
    (hφ : ∀ (W W' : X.Opens) (h : W ≤ V) (h' : W' ≤ W) (s : Γ(F, W)),
      φ W' (h'.trans h) (resM F h' s) = resM G h' (φ W h s)) : Γ(homMod F G, V) :=
  (⟨fun W => φ W.1 W.2, hφ⟩ : homGroup F G V)
@[simp] theorem homApp_homMk (φ : ∀ W : X.Opens, W ≤ V → (Γ(F, W) →ₗ[Γ(X, W)] Γ(G, W))) (hφ)
    (h : W ≤ V) : homApp (homMk φ hφ) h = φ W h := rfl
@[ext] theorem hom_ext {φ ψ : Γ(homMod F G, V)}
    (e : ∀ (W : X.Opens) (h : W ≤ V) (s : Γ(F, W)), homApp φ h s = homApp ψ h s) : φ = ψ := by
  have key := @Subtype.ext _ _ (show homGroup F G V from φ) (show homGroup F G V from ψ)
    (funext fun T => LinearMap.ext (e T.1 T.2))
  exact key
@[simp] theorem homApp_zero (h : W ≤ V) : homApp (0 : Γ(homMod F G, V)) h = 0 := rfl
@[simp] theorem homApp_add (φ ψ : Γ(homMod F G, V)) (h : W ≤ V) :
    homApp (φ + ψ) h = homApp φ h + homApp ψ h := rfl
@[simp] theorem homApp_smul (a : Γ(X, V)) (φ : Γ(homMod F G, V)) (h : W ≤ V) :
    homApp (a • φ) h = resG X h a • homApp φ h := rfl
theorem homApp_sum {κ : Type*} (t : Finset κ) (φ : κ → Γ(homMod F G, V)) (h : W ≤ V) :
    homApp (∑ k ∈ t, φ k) h = ∑ k ∈ t, homApp (φ k) h := by
  classical
  refine Finset.induction_on t (by simp only [Finset.sum_empty, homApp_zero]) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, homApp_add, ih]
@[simp] theorem homApp_res (φ : Γ(homMod F G, V)) (h : W ≤ V) {T : X.Opens} (h' : T ≤ W) :
    homApp (resM (homMod F G) h φ) h' = homApp φ (h'.trans h) := rfl
variable (F G) in

def homGlobalEquiv : Γ(homMod F G, ⊤) ≃+ (F ⟶ G) where
  toFun φ := homOfLinear (fun _ => homApp φ le_top) fun h s => homApp_resM φ le_top h s
  invFun φ := homMk (fun W _ => appLinear φ W) fun _ _ _ h s => app_resM φ h s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
@[simp] theorem homGlobalEquiv_app (φ : Γ(homMod F G, ⊤)) (s : Γ(F, V)) :
    (homGlobalEquiv F G φ).app V s = homApp φ le_top s := rfl
def homMap {F' G' : X.Modules} (α : F' ⟶ F) (β : G ⟶ G') : homMod F G ⟶ homMod F' G' :=
  homOfLinear (fun V =>
    { toFun φ := homMk (fun W h => appLinear β W ∘ₗ homApp φ h ∘ₗ appLinear α W)
        fun W W' h h' s => by
          simp only [LinearMap.comp_apply, appLinear_apply, app_resM, homApp_resM φ h h']
      map_add' := fun φ ψ => hom_ext fun W h s => map_add (appLinear β W) _ _
      map_smul' := fun a φ => hom_ext fun W h s => map_smul (appLinear β W) _ _ })
    fun _ _ => rfl
@[simp] theorem homApp_homMap {F' G' : X.Modules} (α : F' ⟶ F) (β : G ⟶ G')
    (φ : Γ(homMod F G, V)) (h : W ≤ V) (s : Γ(F', W)) :
    homApp ((homMap α β).app V φ) h s = β.app W (homApp φ h (α.app W s)) := rfl
variable (F) in

def dual : X.Modules := homMod F (structureModule X)
def dualApp (l : Γ(dual F, V)) (h : W ≤ V) : Γ(F, W) →ₗ[Γ(X, W)] Γ(X, W) := homApp l h
theorem dualApp_resM (l : Γ(dual F, V)) (h : W ≤ V) {T : X.Opens} (h' : T ≤ W) (s : Γ(F, W)) :
    dualApp l (h'.trans h) (resM F h' s) = resG X h' (dualApp l h s) := by
  exact homApp_resM l h h' s
def dualMk (l : ∀ W : X.Opens, W ≤ V → (Γ(F, W) →ₗ[Γ(X, W)] Γ(X, W)))
    (hl : ∀ (W W' : X.Opens) (h : W ≤ V) (h' : W' ≤ W) (s : Γ(F, W)),
      l W' (h'.trans h) (resM F h' s) = resG X h' (l W h s)) : Γ(dual F, V) :=
  homMk (G := structureModule X) l hl
@[simp] theorem dualApp_dualMk (l : ∀ W : X.Opens, W ≤ V → (Γ(F, W) →ₗ[Γ(X, W)] Γ(X, W))) (hl)
    (h : W ≤ V) : dualApp (dualMk l hl) h = l W h := rfl
@[ext] theorem dual_ext {l l' : Γ(dual F, V)}
    (e : ∀ (W : X.Opens) (h : W ≤ V) (s : Γ(F, W)), dualApp l h s = dualApp l' h s) : l = l' := by
  exact hom_ext e
@[simp] theorem dualApp_zero (h : W ≤ V) : dualApp (0 : Γ(dual F, V)) h = 0 := rfl
@[simp] theorem dualApp_add (l l' : Γ(dual F, V)) (h : W ≤ V) :
    dualApp (l + l') h = dualApp l h + dualApp l' h := rfl
@[simp] theorem dualApp_smul (a : Γ(X, V)) (l : Γ(dual F, V)) (h : W ≤ V) :
    dualApp (a • l) h = resG X h a • dualApp l h := rfl
theorem dualApp_sum {κ : Type*} (t : Finset κ) (l : κ → Γ(dual F, V)) (h : W ≤ V) :
    dualApp (∑ k ∈ t, l k) h = ∑ k ∈ t, dualApp (l k) h := by
  exact homApp_sum t l h
@[simp] theorem dualApp_res (l : Γ(dual F, V)) (h : W ≤ V) {T : X.Opens} (h' : T ≤ W) :
    dualApp (resM (dual F) h l) h' = dualApp l (h'.trans h) := rfl
def dualMap (φ : F ⟶ G) : dual G ⟶ dual F := homMap φ (𝟙 _)
@[simp] theorem dualApp_dualMap (φ : F ⟶ G) (l : Γ(dual G, V)) (h : W ≤ V) (s : Γ(F, W)) :
    dualApp ((dualMap φ).app V l) h s = dualApp l h (φ.app W s) := rfl
@[simp] theorem dualMap_id : dualMap (𝟙 F) = 𝟙 (dual F) := rfl
theorem dualMap_comp (φ : F ⟶ G) (ψ : G ⟶ H) : dualMap (φ ≫ ψ) = dualMap ψ ≫ dualMap φ := rfl
theorem dualMap_add (φ ψ : F ⟶ G) : dualMap (φ + ψ) = dualMap φ + dualMap ψ := by
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext l W h s
  first
  | simp [dualApp_dualMap]
  | (rw [dualApp_dualMap]; simp)
@[simp] theorem dualMap_zero : dualMap (0 : F ⟶ G) = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext l W h s
  first
  | simp [dualApp_dualMap]
  | (rw [dualApp_dualMap]; simp)
@[simp] theorem dualMap_smulHom (a : Γ(X, ⊤)) : dualMap (smulHom F a) = smulHom (dual F) a := by
  have key : ∀ (M : X.Modules) (T : X.Opens) (x : Γ(M, T)),
      (smulHom M a).app T x = restrictGlobal X T a • x := fun M T x => rfl
  have key2 : ∀ T : X.Opens, restrictGlobal X T a = resG X le_top a := fun T => by
    first
    | rfl
    | simp [restrictGlobal, resG]
    | (unfold restrictGlobal resG; rfl)
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext l W h s
  rw [dualApp_dualMap, key, key, dualApp_smul, map_smul, LinearMap.smul_apply, key2, key2, resG_resG]
variable (X) in

@[simps] def dualFunctor : X.Modulesᵒᵖ ⥤ X.Modules where
  obj F := dual F.unop
  map φ := dualMap φ.unop
instance : (dualFunctor X).Additive where
  map_add := dualMap_add _ _
@[simps] def dualIso (φ : F ≅ G) : dual G ≅ dual F where
  hom := dualMap φ.hom
  inv := dualMap φ.inv
  hom_inv_id := by rw [← dualMap_comp, φ.inv_hom_id, dualMap_id]
  inv_hom_id := by rw [← dualMap_comp, φ.hom_inv_id, dualMap_id]
instance mono_dualMap (φ : F ⟶ G) [Epi φ] : Mono (dualMap φ) := by
  refine QCoh.mono_of_locally_app_injective _ fun V _ hx => ⟨V, hx, le_rfl,
    (injective_iff_map_eq_zero _).2 fun l hl => dual_ext fun W h s => ?_⟩
  have H (x : W) : ∃ (T : X.Opens) (h' : T ≤ W), x.1 ∈ T ∧ ∃ t, φ.app T t = resM G h' s := by
    obtain ⟨t, ht⟩ := QCoh.stalkLinear_surjective φ x.1 (G.presheaf.germ W x x.2 s)
    obtain ⟨T, hT, hxT, t, rfl⟩ := Twist.exists_germ_eq_of_mem x.2 t
    rw [QCoh.stalkLinear_germ, ← germ_resM hT hxT] at ht
    obtain ⟨T', hxT', i₁, i₂, e⟩ := G.presheaf.germ_eq x.1 hxT hxT _ _ ht
    exact ⟨T', i₁.le.trans hT, hxT', resM F i₁.le t,
      (app_resM φ _ t).trans (e.trans (resM_resM hT i₂.le s))⟩
  choose T hT hx t ht using H
  refine fun_ext_of_cover T hT (fun x hxW => Opens.mem_iSup.2 ⟨⟨x, hxW⟩, hx _⟩) fun x => ?_
  rw [← dualApp_resM, ← ht, ← dualApp_dualMap, hl]
  exact (map_zero _).symm
variable (F) in

def cartierDualToBidual : F ⟶ dual (dual F) :=
  homOfLinear (fun V =>
    { toFun s := dualMk (fun W h =>
        { toFun l := dualApp l le_rfl (resM F h s)
          map_add' := fun _ _ => rfl
          map_smul' := fun a l => by
            rw [dualApp_smul, resG_self]; rfl })
        fun W W' h h' l => by
          change dualApp l h' (resM F _ s) = resG X h' (dualApp l le_rfl (resM F h s))
          rw [← dualApp_resM, resM_resM]
      map_add' := fun s t => dual_ext fun W h l => by
        change dualApp l le_rfl (resM F h (s + t)) = _
        rw [map_add, map_add]; rfl
      map_smul' := fun a s => dual_ext fun W h l => by
        change dualApp l le_rfl (resM F h (a • s)) = _
        rw [resM_smul, map_smul]; rfl })
    fun h s => dual_ext fun W h' l => congrArg (dualApp l le_rfl) (resM_resM h h' s)
@[simp] theorem dualSheafSectionApply_toBidual (s : Γ(F, V)) (h : W ≤ V) (l : Γ(dual F, W)) :
    dualApp ((cartierDualToBidual F).app V s) h l = dualApp l le_rfl (resM F h s) := rfl
@[reassoc] theorem toBidual_naturality_dualSheafTranspose (φ : F ⟶ G) :
    φ ≫ cartierDualToBidual G = cartierDualToBidual F ≫ dualMap (dualMap φ) := by
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext s W h l
  first
  | simp [dualSheafSectionApply_toBidual, dualApp_dualMap, app_resM]
  | (simp only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, dualSheafSectionApply_toBidual, dualApp_dualMap, app_resM])
namespace IsFrame
variable {e : ι → Γ(F, U)}
def coord (he : IsFrame e) (i : ι) : Γ(dual F, U) :=
  dualMk (fun _ h => (he.basis h).coord i) fun _ _ h h' s => he.repr_resM h h' s i
@[simp] theorem dualApp_coord (he : IsFrame e) (i : ι) (h : V ≤ U) (s : Γ(F, V)) :
    dualApp (he.coord i) h s = (he.basis h).repr s i := rfl
theorem dualApp_coord_frame [DecidableEq ι] (he : IsFrame e) (i j : ι) (h : V ≤ U) :
    dualApp (he.coord i) h (resM F h (e j)) = if j = i then 1 else 0 := by
  rw [he.dualApp_coord, ← he.basis_apply h j, Module.Basis.repr_self, Finsupp.single_apply]
theorem dual_ext (he : IsFrame e) (h : V ≤ U) {l l' : Γ(dual F, V)}
    (H : ∀ i, dualApp l le_rfl (resM F h (e i)) = dualApp l' le_rfl (resM F h (e i))) : l = l' := by
  refine VB.dual_ext fun W h' s => ?_
  have key : ∀ m : Γ(VB.dual F, V), dualApp m h' s =
      ∑ i, (he.basis (h'.trans h)).repr s i * resG X h' (dualApp m le_rfl (resM F h (e i))) := by
    intro m
    conv_lhs => rw [← (he.basis (h'.trans h)).sum_repr s]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, he.basis_apply, ← dualApp_resM m le_rfl h', resM_resM, smul_eq_mul]
  rw [key l, key l']
  simp only [H]
theorem dualApp_sum_smul_coord_eq (he : IsFrame e) (h : V ≤ U) (c : ι → Γ(X, V)) (j : ι) :
    dualApp (∑ i, c i • resM (VB.dual F) h (he.coord i)) le_rfl (resM F h (e j)) = c j := by
  classical
  rw [dualApp_sum, LinearMap.sum_apply]
  simp only [dualApp_smul, resG_self, dualApp_res, LinearMap.smul_apply, smul_eq_mul,
    he.dualApp_coord_frame]
  simp
theorem dual (he : IsFrame e) : IsFrame he.coord := by
  intro V h
  constructor
  · intro c c' hcc
    funext j
    have hj := congrArg (fun l => dualApp l le_rfl (resM F h (e j))) hcc
    simp only [Fintype.linearCombination_apply, dualApp_sum_smul_coord_eq] at hj
    exact hj
  · intro l
    refine ⟨fun i => dualApp l le_rfl (resM F h (e i)), ?_⟩
    rw [Fintype.linearCombination_apply]
    exact he.dual_ext h fun j => by rw [dualApp_sum_smul_coord_eq]
end IsFrame
variable {r : ℕ}
theorem IsVB.dual (h : IsVB F r) : IsVB (dual F) r := by
  intro x
  obtain ⟨U, e, hx, he⟩ := h x
  exact ⟨U, he.coord, hx, he.dual⟩
theorem isIso_of_frames (φ : F ⟶ G) (h : ∀ x : X, ∃ (U : X.Opens) (e : ι → Γ(F, U)), x ∈ U ∧
    IsFrame e ∧ IsFrame fun i => φ.app U (e i)) : IsIso φ := by
  have hb : ∀ x : X, Function.Bijective (QCoh.stalkLinear φ x) := by
    intro x
    obtain ⟨U, e, hx, he, he'⟩ := h x
    have key : QCoh.stalkLinear φ x =
        ((he.stalkBasis x hx).equiv (he'.stalkBasis x hx) (Equiv.refl ι)).toLinearMap := by
      refine (he.stalkBasis x hx).ext fun i => ?_
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, IsFrame.stalkBasis_apply,
        IsFrame.stalkBasis_apply, QCoh.stalkLinear_germ]
    rw [key]
    exact LinearEquiv.bijective _
  have : Mono φ := (QCoh.mono_iff_stalkLinear_injective φ).2 fun x => (hb x).1
  have : Epi φ := (QCoh.epi_iff_stalkLinear_surjective φ).2 fun x => (hb x).2
  exact isIso_of_mono_of_epi φ
variable (X) in

def dualFreeIso (ι : Type) [Fintype ι] : freeModule X ι ≅ dual (freeModule X ι) :=
  (isFrame_freeFrame X ι).iso (isFrame_freeFrame X ι).dual
namespace IsFrame
variable [DecidableEq ι] {U' U'' : X.Opens} {e : ι → Γ(F, U)} {e' : ι → Γ(F, U')}
  {e'' : ι → Γ(F, U'')}
theorem resG_det (he : IsFrame e) (h : V ≤ U) (h' : W ≤ V) (s : ι → Γ(F, V)) :
    resG X h' ((he.basis h).det s) = (he.basis (h'.trans h)).det fun i => resM F h' (s i) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply]
  exact (he.repr_resM h h' (s j) i).symm
def detUnit (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) (h' : V ≤ U') : Γ(X, V)ˣ where
  val := (he.basis h).det (he'.basis h')
  inv := (he'.basis h').det (he.basis h)
  val_inv := by rw [Module.Basis.det_mul_det, Module.Basis.det_self]
  inv_val := by rw [Module.Basis.det_mul_det, Module.Basis.det_self]
theorem val_detUnit (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) (h' : V ≤ U') :
    (he.detUnit he' h h' : Γ(X, V)) = (he.basis h).det fun i => resM F h' (e' i) := by
  show (he.basis h).det (he'.basis h') = _
  rw [he'.coe_basis h']
theorem res_detUnit (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) (h' : V ≤ U') (hW : W ≤ V) :
    Semi.res hW (he.detUnit he' h h') = he.detUnit he' (hW.trans h) (hW.trans h') := by
  apply Units.ext
  rw [val_res, val_detUnit, val_detUnit, resG_det]
  simp only [resM_resM]
theorem detUnit_self (he : IsFrame e) (h h' : V ≤ U) : he.detUnit he h h' = 1 := by
  exact Units.ext (Module.Basis.det_self (he.basis h))
theorem detUnit_mul (he : IsFrame e) (he' : IsFrame e') (he'' : IsFrame e'') (h : V ≤ U)
    (h' : V ≤ U') (h'' : V ≤ U'') :
    he.detUnit he' h h' * he'.detUnit he'' h' h'' = he.detUnit he'' h h'' := by
  exact Units.ext (Module.Basis.det_mul_det (he.basis h) (he'.basis h') (he''.basis h''))
theorem det_eq_detUnit_mul (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) (h' : V ≤ U')
    (s : ι → Γ(F, V)) :
    (he.basis h).det s = he.detUnit he' h h' * (he'.basis h').det s := by
  show (he.basis h).det s = (he.basis h).det (he'.basis h') * (he'.basis h').det s
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
    Module.Basis.toMatrix_mul_toMatrix]
end IsFrame
variable (F r) in

structure Chart where

  U : X.Opens

  e : Fin r → Γ(F, U)

  isFrame : IsFrame e
variable (F r) in

def det : LB X where
  ι := Chart F r
  U c := c.U
  g c c' := c.isFrame.detUnit c'.isFrame inf_le_left inf_le_right
theorem isLB_det_iff : (det F r).IsLB ↔ IsVB F r := by
  constructor
  · intro hL x
    have hx : x ∈ (⨆ c, (det F r).U c) := by rw [hL.1]; trivial
    obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact ⟨c.U, c.e, hc, c.isFrame⟩
  · intro h
    refine LB.IsLB.mk ?_ ?_ ?_
    · rw [eq_top_iff]
      intro x _
      obtain ⟨U, e, hx, he⟩ := h x
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, e, he⟩, hx⟩
    · intro c
      exact (IsFrame.res_detUnit _ _ _ _ _).trans (IsFrame.detUnit_self _ _ _)
    · intro i j k
      exact (congrArg₂ (· * ·) (IsFrame.res_detUnit _ _ _ _ _) (IsFrame.res_detUnit _ _ _ _ _)).trans
        ((IsFrame.detUnit_mul _ _ _ _ _ _).trans (IsFrame.res_detUnit _ _ _ _ _).symm)
theorem IsVB.isLB_det (h : IsVB F r) : (det F r).IsLB := isLB_det_iff.2 h
def wedgeFun (s : Fin r → Γ(F, V)) : Γ(toMod (det F r), V) :=
  LB.mkSec (fun c : Chart F r =>
      (c.isFrame.basis (inf_le_right : V ⊓ c.U ≤ c.U)).det fun i => resM F inf_le_left (s i))
    fun c c' => by
      refine (c.isFrame.resG_det _ _ _).trans (Eq.trans ?_ (congrArg₂ (· * ·)
        (congrArg Units.val (IsFrame.res_detUnit _ _ _ _ _)) (c'.isFrame.resG_det _ _ _)).symm)
      exact (c.isFrame.det_eq_detUnit_mul c'.isFrame _ inf_le_right _).trans
        (congrArg _ (congrArg _ (funext fun i => (resM_resM _ _ _).trans (resM_resM _ _ _).symm)))
def detCoord (t : Γ(toMod (det F r), V)) (c : Chart F r) : Γ(X, V ⊓ c.U) := LB.coord t c
theorem det_sec_ext {t t' : Γ(toMod (det F r), V)} (h : ∀ c, detCoord t c = detCoord t' c) :
    t = t' := LB.sec_ext h
@[simp] theorem detCoord_add (t t' : Γ(toMod (det F r), V)) (c : Chart F r) :
    detCoord (t + t') c = detCoord t c + detCoord t' c := rfl
@[simp] theorem detCoord_smul (a : Γ(X, V)) (t : Γ(toMod (det F r), V)) (c : Chart F r) :
    detCoord (a • t) c = resG X inf_le_left a * detCoord t c := rfl
@[simp] theorem detCoord_zero (c : Chart F r) : detCoord (0 : Γ(toMod (det F r), V)) c = 0 := rfl
theorem detCoord_wedgeFun (s : Fin r → Γ(F, V)) (c : Chart F r) :
    detCoord (wedgeFun s) c =
      (c.isFrame.basis (inf_le_right : V ⊓ c.U ≤ c.U)).det fun i => resM F inf_le_left (s i) := rfl
variable (F r V) in

def wedge : Γ(F, V) [⋀^Fin r]→ₗ[Γ(X, V)] Γ(toMod (det F r), V) where
  toFun := wedgeFun
  map_update_add' s j a b := det_sec_ext fun c => by
    simp only [detCoord_add, detCoord_wedgeFun,
      Function.apply_update (fun _ => resM F (inf_le_left : V ⊓ c.U ≤ V)) s j,
      map_add, AlternatingMap.map_update_add]
  map_update_smul' s j a b := det_sec_ext fun c => by
    simp only [detCoord_smul, detCoord_wedgeFun,
      Function.apply_update (fun _ => resM F (inf_le_left : V ⊓ c.U ≤ V)) s j,
      resM_smul, AlternatingMap.map_update_smul, smul_eq_mul]
  map_eq_zero_of_eq' s i j e hij := det_sec_ext fun c => by
    rw [detCoord_wedgeFun, detCoord_zero]
    exact AlternatingMap.map_eq_zero_of_eq _ _ (congrArg (resM F inf_le_left) e) hij
theorem detCoord_wedge (s : Fin r → Γ(F, V)) (c : Chart F r) :
    detCoord (wedge F V r s) c =
      (c.isFrame.basis (inf_le_right : V ⊓ c.U ≤ c.U)).det fun i => resM F inf_le_left (s i) := rfl
theorem resM_wedge (h : W ≤ V) (s : Fin r → Γ(F, V)) :
    resM _ h (wedge F V r s) = wedge F W r fun i => resM F h (s i) := by
  refine det_sec_ext fun c => ?_
  rw [detCoord_wedge (V := W)]
  have e : detCoord (resM (toMod (det F r)) h (wedge F V r s)) c =
      resG X (inf_le_inf_right c.U h) (detCoord (wedge F V r s) c) := rfl
  rw [e, detCoord_wedge, IsFrame.resG_det]
  simp only [resM_resM]
theorem wedge_frame (h : IsVB F r) (c : Chart F r) :
    wedge F c.U r c.e = LB.chartSec h.isLB_det c := by
  refine det_sec_ext fun c' => ?_
  rw [detCoord_wedge]
  refine Eq.trans ?_ (LB.coord_chartSec (L := det F r) h.isLB_det c c').symm
  refine Eq.trans ?_ (congrArg (resG X _) (IsFrame.val_detUnit c'.isFrame c.isFrame inf_le_left inf_le_right)).symm
  refine Eq.trans ?_ (IsFrame.resG_det c'.isFrame _ _ _).symm
  congr 1
  funext i
  exact (resM_resM _ _ (c.e i)).symm
theorem IsFrame.wedge (h : IsVB F r) {e : Fin r → Γ(F, U)} (he : IsFrame e) :
    IsFrame fun _ : Fin 1 => wedge F U r e := by
  have H := isFrame_chartSec h.isLB_det (⟨U, e, he⟩ : Chart F r)
  rw [← wedge_frame h (⟨U, e, he⟩ : Chart F r)] at H
  exact H
def IsVB.isoDet (h : IsVB F 1) : F ≅ toMod (det F 1) :=
  let φ : F ⟶ toMod (det F 1) := homOfLinear
    (fun V => (AlternatingMap.ofSubsingleton _ _ _ (0 : Fin 1)).symm (wedge F V 1))
    fun hW s => (resM_wedge hW fun _ => s).symm
  haveI : IsIso φ := isIso_of_frames _ fun x =>
    have ⟨U, e, hx, he⟩ := h x
    ⟨U, e, hx, he, by
      have (i : Fin 1) : φ.app U (e i) = wedge F U 1 e :=
        congrArg (wedge F U 1) (funext fun j => congrArg e (Subsingleton.elim _ _))
      rw [funext this]
      exact he.wedge h⟩
  asIso φ
example {e : Fin 2 → Γ(F, U)} (he : IsFrame e) :
    (he.detUnit (he.comp_equiv (Equiv.swap 0 1)) le_rfl le_rfl : Γ(X, U)) = -1 := by
  rw [IsFrame.val_detUnit]
  have := (he.basis le_rfl).det.map_swap (he.basis le_rfl) (i := 0) (j := 1) (by decide)
  rw [Module.Basis.det_self, he.coe_basis] at this
  exact this
end GlobalTheory.VB


