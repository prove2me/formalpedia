-- Prove2me | Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:31:56.498496+00:00
-- url     : https://prove2.me/theorems/9507af33-b6fa-5876-9889-049afe5b3b7e
-- title:
--   Is Iso Quot To Im Omega Lie Of Split
-- statement:
--   Definitions and structural lemmas for Is Iso Quot To Im Omega Lie Of Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsIsoQuotToImOmegaLieOfSplit.lean

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_2c.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualDualMapEigenImageInclusion
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_bd.hex_19.Thm_GlobalTheory_Conormal_IsChart_d_surjective
import Theorems.hex_2f.hex_6f.Thm_GlobalTheory_Conormal_baseMap_d
import Theorems.hex_3a.hex_d7.Thm_GlobalTheory_Conormal_isIso_baseMap
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_0a.hex_d2.Thm_GlobalTheory_Conormal_map_d
import Theorems.hex_8c.hex_85.Thm_GlobalTheory_Conormal_map_eq_zero
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_45.hex_23.Thm_GlobalTheory_Conormal_prod_hom_ext
import Theorems.hex_4b.hex_fb.Thm_GlobalTheory_Conormal_pullback_hom_ext
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_DualPull_isIso_theta
import Theorems.hex_80.hex_7e.Thm_GlobalTheory_DualPull_theta_naturality
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_LieVB_hom_ext_of_isFrame
import Theorems.hex_18.hex_3d.Thm_GlobalTheory_LieVB_isEquivariant_toBidual
import Theorems.hex_1b.hex_7d.Thm_GlobalTheory_LieVB_isFrame_d_Spec
import Theorems.hex_99.hex_4c.Thm_GlobalTheory_LieVB_isZero_eigenIm_of_actsThrough
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_SplitTorus_torusMap_appTop_chi
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_VB_IsFrame_map_iso
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_VB_IsSplitBy_exists_eq
import Theorems.hex_0b.hex_16.Thm_GlobalTheory_VB_IsVB_isIso_toBidual_of_local_frames
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_14.hex_4d.Thm_GlobalTheory_VB_IsVB_rank_unique
import Theorems.hex_be.hex_dc.Thm_GlobalTheory_VB_isFrame_freeFrame
import Theorems.hex_9c.hex_5c.Thm_GlobalTheory_VB_isFrame_one
import Theorems.hex_9b.hex_21.Thm_GlobalTheory_VB_isVB_zero_iff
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
import Theorems.hex_1f.hex_79.Thm_P2M_GlobalTheory_LieVB_isIso_eigenIm__49ddbbc294b4
import Theorems.hex_fd.hex_4c.Thm_P2M_GlobalTheory_LieVB_isIso_eigenIm__of_actsThrough_1016fd32b75d
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_ed.hex_eb.Thm_P2M_GlobalTheory_VB_ActsThrough_isIso_eigen__41e9cce7bbf4
import Theorems.hex_17.hex_a9.Thm_P2M_GlobalTheory_VB_IsSplitBy_isIso_eigen__eigen__bcaf48cd6269
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC pullbackSections)
open GlobalTheory.DualPull (adj adj_app pull_ext appLE_resG resG_appLE theta toCut ofCut cutEquiv)
open GlobalTheory.VB GlobalTheory.Conormal
namespace GlobalTheory.LieVB
variable {S S' : Scheme.{0}}
theorem le_preimage_top {X Y : Scheme.{0}} (f : X ⟶ Y) (V : X.Opens) : V ≤ f ⁻¹ᵁ ⊤ := le_top
theorem appLE_top {X Y : Scheme.{0}} (f : X ⟶ Y) (a : Γ(Y, ⊤)) :
    f.appLE ⊤ ⊤ (le_preimage_top f ⊤) a = f.appTop a :=
  congr($(Scheme.Hom.appLE_eq_app f (U := ⊤)) a)
section Pointed
variable {T T' T'' : Over S}
def sec (s : 𝟙_ (Over S) ⟶ T) : S ⟶ T.left := s.left
theorem sec_hom (s : 𝟙_ (Over S) ⟶ T) : sec s ≫ T.hom = 𝟙 S := Over.w s
instance quasiCompact_sec (s : 𝟙_ (Over S) ⟶ T) [QuasiSeparated T.hom] : QuasiCompact (sec s) :=
  have : QuasiCompact (sec s ≫ T.hom) := sec_hom s ▸ inferInstance
  .of_comp _ T.hom
variable {s : 𝟙_ (Over S) ⟶ T} {s' : 𝟙_ (Over S) ⟶ T'} {s'' : 𝟙_ (Over S) ⟶ T''}
def cotMap (φ : T' ⟶ T) (h : s' ≫ φ = s) : conormal (sec s) ⟶ conormal (sec s') :=
  map (sec_hom s') (Over.w φ) (congrArg (·.left) h)
theorem cotMap_d (φ : T' ⟶ T) (h : s' ≫ φ = s) {V : S.Opens} {W : T.left.Opens}
    {W' : T'.left.Opens} (hW : V ≤ sec s ⁻¹ᵁ W) (hW' : V ≤ sec s' ⁻¹ᵁ W') (k : W' ≤ φ.left ⁻¹ᵁ W)
    (f : Γ(T.left, W)) : (cotMap φ h).app V (d (sec_hom s) hW f) =
      d (sec_hom s') hW' (φ.left.appLE W W' k f) := map_d _ _ _ _ _ _ _ _
theorem cotMap_id {φ : T ⟶ T} (hφ : φ = 𝟙 T) (h : s ≫ φ = s) : cotMap φ h = 𝟙 _ :=
  map_id _ (congrArg (·.left) hφ) _ _
theorem cotMap_comp {φ : T' ⟶ T} {ψ : T'' ⟶ T'} (h : s' ≫ φ = s) (h' : s'' ≫ ψ = s')
    {χ : T'' ⟶ T} (hχ : ψ ≫ φ = χ) (h'' : s'' ≫ χ = s) : cotMap φ h ≫ cotMap ψ h' = cotMap χ h'' :=
  map_comp (sec_hom s) _ _ _ _ _ _ (congrArg (·.left) hχ) _ _
theorem cotMap_eq_zero {φ : T' ⟶ T} (hφ : toUnit T' ≫ s = φ) (h : s' ≫ φ = s) : cotMap φ h = 0 :=
  map_eq_zero (sec_hom s) _ _ _ (congrArg (·.left) hφ)
theorem cotMap_prod [QuasiSeparated T.hom] [QuasiSeparated T'.hom]
    (i₁ : s ≫ lift (𝟙 T) (toUnit T ≫ s') = lift s s') (i₂ : s' ≫ lift (toUnit T' ≫ s) (𝟙 T') = lift s s')
    (p₁ : lift s s' ≫ fst T T' = s) (p₂ : lift s s' ≫ snd T T' = s') :
    cotMap _ i₁ ≫ cotMap _ p₁ + cotMap _ i₂ ≫ cotMap _ p₂ = 𝟙 _ := by
  have : QuasiSeparated (T ⊗ T').hom :=
    inferInstanceAs (QuasiSeparated (pullback.fst T.hom T'.hom ≫ T.hom))
  have c₁ : s' ≫ toUnit T' ≫ s = s := by simp
  have c₂ : s ≫ toUnit T ≫ s' = s' := by simp
  have d₁ := Category.comp_id s
  have d₂ := Category.comp_id s'
  refine prod_hom_ext (sec_hom s') (IsPullback.of_hasPullback T.hom T'.hom) (sec_hom (lift s s'))
    (Over.w (fst T T')) (Over.w (snd T T')) (congrArg (·.left) p₁) (congrArg (·.left) p₂) ?_ ?_
  · change cotMap _ p₁ ≫ _ = cotMap _ p₁ ≫ _
    rw [Preadditive.comp_add, reassoc_of% cotMap_comp p₁ i₁ (lift_fst _ _) d₁,
      reassoc_of% cotMap_comp p₁ i₂ (lift_fst _ _) c₁, cotMap_id rfl, cotMap_eq_zero rfl c₁,
      zero_comp, add_zero, Category.id_comp, Category.comp_id]
  · change cotMap _ p₂ ≫ _ = cotMap _ p₂ ≫ _
    rw [Preadditive.comp_add, reassoc_of% cotMap_comp p₂ i₁ (lift_snd _ _) c₂,
      reassoc_of% cotMap_comp p₂ i₂ (lift_snd _ _) d₂, cotMap_id rfl, cotMap_eq_zero rfl c₂,
      zero_comp, zero_add, Category.id_comp, Category.comp_id]
theorem cotMap_mul {G : Over S} [GrpObj G] [QuasiSeparated G.hom] {x y : T ⟶ G} (hx : s ≫ x = η)
    (hy : s ≫ y = η) (h : s ≫ (x * y) = η) : cotMap (x * y) h = cotMap x hx + cotMap y hy := by
  have hm : lift η η ≫ μ[G] = η := by simpa using lift_comp_one_left (𝟙 _) η[G]
  have hl : s ≫ lift x y = lift η η := by rw [comp_lift, hx, hy]
  have i₁ : η ≫ lift (𝟙 G) (toUnit G ≫ η) = lift η[G] η[G] := by simp
  have i₂ : η ≫ lift (toUnit G ≫ η) (𝟙 G) = lift η[G] η[G] := by simp
  have p₁ := lift_fst η[G] η[G]
  have p₂ := lift_snd η[G] η[G]
  have d := Category.comp_id η[G]
  rw [← cotMap_comp hm hl (Hom.mul_def x y).symm, ← Category.id_comp (cotMap _ hl),
    ← cotMap_prod i₁ i₂ p₁ p₂, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
    Category.assoc, cotMap_comp p₁ hl (lift_fst x y) hx, cotMap_comp p₂ hl (lift_snd x y) hy,
    reassoc_of% cotMap_comp hm i₁ (lift_comp_one_right (𝟙 G) _) d,
    reassoc_of% cotMap_comp hm i₂ (lift_comp_one_left _ (𝟙 G)) d, cotMap_id rfl, Category.id_comp,
    Category.id_comp]
end Pointed
section Def
variable (G : Over S) [GrpObj G]
abbrev unitSec : S ⟶ G.left := sec η[G]
def omega : S.Modules := conormal (unitSec G)
abbrev Lie : S.Modules := dual (omega G)
def dUnit {V : S.Opens} {W : G.left.Opens} (h : V ≤ unitSec G ⁻¹ᵁ W) :
    Γ(G.left, W) →+ Γ(omega G, V) := d (sec_hom η[G]) h
section dUnit
variable {U V V' : S.Opens} {W W' : G.left.Opens}
theorem dUnit_mul (h : V ≤ unitSec G ⁻¹ᵁ W) (f g : Γ(G.left, W)) : dUnit G h (f * g) =
    (unitSec G).appLE W V h f • dUnit G h g + (unitSec G).appLE W V h g • dUnit G h f :=
  d_mul _ h f g
end dUnit
def omegaHomEquiv (F : S.Modules) : (omega G ⟶ F) ≃ Der G.hom (unitSec G) F :=
  homEquivDer F (sec_hom η[G])
def lieEquivDer : Γ(Lie G, ⊤) ≃ Der G.hom (unitSec G) (structureModule S) :=
  (homGlobalEquiv (omega G) (structureModule S)).toEquiv.trans (omegaHomEquiv G _)
instance (priority := 100) quasiSeparated_of_isSemiAbelian [h : IsSemiAbelian G] :
    QuasiSeparated G.hom :=
  have := h.separated
  inferInstance
variable [QuasiSeparated G.hom]
instance isQuasicoherent_omega : (omega G).IsQuasicoherent := isQuasicoherent_conormal _
open scoped TensorProduct in

def omegaKaehlerEquiv {U : S.Opens} {W : G.left.Opens} (c : IsChart G.hom (unitSec G) U W) :
    letI := c.algebra; letI := QCoh.appLEAlgebra (unitSec G) c.le
    Γ(omega G, U) ≃ₗ[Γ(S, U)] Γ(S, U) ⊗[Γ(G.left, W)] Ω[Γ(G.left, W)⁄Γ(S, U)] :=
  c.kaehlerEquiv (sec_hom η[G])
omit [QuasiSeparated G.hom] in
variable {G} in

def omegaIsoDualLie {g : ℕ} (h : IsVB (omega G) g) : omega G ≅ dual (Lie G) :=
  @asIso _ _ _ _ (cartierDualToBidual (omega G)) h.isIso_toBidual_of_local_frames
end Def
section Map
variable {G H K : Over S} [GrpObj G] [GrpObj H] [GrpObj K]
def omegaMap (φ : G ⟶ H) [IsMonHom φ] : omega H ⟶ omega G := cotMap φ (IsMonHom.one_hom φ)
def lieMap (φ : G ⟶ H) [IsMonHom φ] : Lie G ⟶ Lie H := dualMap (omegaMap φ)
theorem omegaMap_dUnit (φ : G ⟶ H) [IsMonHom φ] {V : S.Opens} {W : H.left.Opens}
    {W' : G.left.Opens} (h : V ≤ unitSec H ⁻¹ᵁ W) (h' : V ≤ unitSec G ⁻¹ᵁ W')
    (k : W' ≤ φ.left ⁻¹ᵁ W) (f : Γ(H.left, W)) :
    (omegaMap φ).app V (dUnit H h f) = dUnit G h' (φ.left.appLE W W' k f) := cotMap_d _ _ _ _ _ _
theorem omegaMap_congr {φ ψ : G ⟶ H} [IsMonHom φ] [IsMonHom ψ] (h : φ = ψ) :
    omegaMap φ = omegaMap ψ := by
  subst h; rfl
@[simp] theorem omegaMap_id : omegaMap (𝟙 G) = 𝟙 _ := cotMap_id rfl _
theorem omegaMap_comp (φ : G ⟶ H) (ψ : H ⟶ K) [IsMonHom φ] [IsMonHom ψ] :
    omegaMap (φ ≫ ψ) = omegaMap ψ ≫ omegaMap φ := (cotMap_comp _ _ rfl _).symm
theorem omegaMap_mul [QuasiSeparated H.hom] (φ ψ : G ⟶ H) [IsMonHom φ] [IsMonHom ψ]
    [IsMonHom (φ * ψ)] : omegaMap (φ * ψ) = omegaMap φ + omegaMap ψ := cotMap_mul _ _ _
@[simp] theorem lieMap_id : lieMap (𝟙 G) = 𝟙 _ := by rw [lieMap, omegaMap_id]; exact dualMap_id
@[simps] def omegaIso (φ : G ≅ H) [IsMonHom φ.hom] : omega H ≅ omega G where
  hom := omegaMap φ.hom
  inv := omegaMap φ.inv
  hom_inv_id := by rw [← omegaMap_comp, omegaMap_congr φ.inv_hom_id, omegaMap_id]
  inv_hom_id := by rw [← omegaMap_comp, omegaMap_congr φ.hom_inv_id, omegaMap_id]
def lieIso (φ : G ≅ H) [IsMonHom φ.hom] : Lie G ≅ Lie H := dualIso (omegaIso φ)
end Map
section Base
variable {G H : Over S} {G' H' : Over S'} [GrpObj G] [GrpObj H] [GrpObj G'] [GrpObj H']
  {f : S' ⟶ S} {φ : G'.left ⟶ G.left} {ψ : H'.left ⟶ H.left}
theorem unitSec_comp (h : IsGrpPullback G' G f φ) : unitSec G' ≫ φ = f ≫ unitSec G := by
  let x := pushPt h.1.w (1 : 𝟙_ (Over S') ⟶ G')
  have h₁ : x * x = x := Over.OverMorphism.ext ((h.2 _ 1 1 x x rfl rfl).trans
    (by rw [_root_.mul_one]; rfl))
  have h₂ := congrArg (·.left) (mul_eq_left.1 h₁)
  have h₃ : (1 : 𝟙_ (Over S') ⟶ G') = η[G'] := by rw [Hom.one_def]; simp
  refine (congrArg (·.left ≫ φ) h₃).symm.trans (h₂.trans ?_)
  exact congrArg (· ≫ unitSec G) (Category.id_comp f)
def omegaBase (h : IsGrpPullback G' G f φ) : (Scheme.Modules.pullback f).obj (omega G) ⟶ omega G' :=
  baseMap (sec_hom η[G']) h.1.w (unitSec_comp h)
theorem omegaBase_dUnit (h : IsGrpPullback G' G f φ) {V : S.Opens} {W : G.left.Opens}
    (hW : V ≤ unitSec G ⁻¹ᵁ W) {T : S'.Opens} (hT : T ≤ f ⁻¹ᵁ V) {W' : G'.left.Opens}
    (hW' : T ≤ unitSec G' ⁻¹ᵁ W') (k : W' ≤ φ ⁻¹ᵁ W) (a : Γ(G.left, W)) :
    (omegaBase h).app T (pullbackSections f _ hT (dUnit G hW a)) =
      dUnit G' hW' (φ.appLE W W' k a) := baseMap_d _ _ _ _ _ _ _ _ _
instance isIso_omegaBase [QuasiSeparated G.hom] (h : IsGrpPullback G' G f φ) :
    IsIso (omegaBase h) :=
  have : QuasiSeparated G'.hom := MorphismProperty.of_isPullback h.1 ‹_›
  isIso_baseMap (sec_hom η[G]) (sec_hom η[G']) h.1 _
theorem omegaBase_naturality (h : IsGrpPullback G' G f φ) (h' : IsGrpPullback H' H f ψ)
    (a : G ⟶ H) (a' : G' ⟶ H') [IsMonHom a] [IsMonHom a'] (w : a'.left ≫ ψ = φ ≫ a.left) :
    (Scheme.Modules.pullback f).map (omegaMap a) ≫ omegaBase h = omegaBase h' ≫ omegaMap a' :=
  pullback_hom_ext (sec_hom η[H]) fun W b => by
    have e₁ : unitSec G ≫ a.left = unitSec H := congrArg (·.left) (IsMonHom.one_hom a)
    have e₂ : unitSec G' ≫ a'.left = unitSec H' := congrArg (·.left) (IsMonHom.one_hom a')
    have k₁ := (le_preimage_of_comp e₁).2 (le_refl (unitSec H ⁻¹ᵁ W))
    have k₂ := le_of_sq (unitSec_comp h) k₁ le_rfl
    have k₃ := le_of_sq (unitSec_comp h') (le_refl (unitSec H ⁻¹ᵁ W)) le_rfl
    have k₄ : φ ⁻¹ᵁ a.left ⁻¹ᵁ W ≤ (φ ≫ a.left) ⁻¹ᵁ W := le_rfl
    have k₅ := (le_preimage_of_comp w).2 k₄
    calc _ = (omegaBase h).app _ (pullbackSections f _ le_rfl
          ((omegaMap a).app _ (dUnit H le_rfl b))) :=
          congrArg _ (QCoh.pullback_map_app_pullbackSections f _ _ _)
      _ = dUnit G' k₂ ((φ ≫ a.left).appLE W _ k₄ b) := by
          rw [omegaMap_dUnit a _ k₁ le_rfl, omegaBase_dUnit h k₁ _ k₂ le_rfl, appLE_appLE rfl]
      _ = (omegaMap a').app _ ((omegaBase h').app _ (pullbackSections f _ le_rfl
          (dUnit H le_rfl b))) := by
          rw [omegaBase_dUnit h' _ _ k₃ le_rfl, omegaMap_dUnit a' k₃ k₂ k₅, appLE_appLE w]
variable [QuasiSeparated G.hom] [QuasiSeparated H.hom]
def lieBase (h : IsGrpPullback G' G f φ) : (Scheme.Modules.pullback f).obj (Lie G) ⟶ Lie G' :=
  theta f (omega G) ≫ dualMap (inv (omegaBase h))
theorem isIso_lieBase (h : IsGrpPullback G' G f φ) {g : ℕ} (hg : IsVB (omega G) g) :
    IsIso (lieBase h) :=
  have := DualPull.isIso_theta f hg
  inferInstanceAs (IsIso (theta f (omega G) ≫ (dualIso (asIso (omegaBase h)).symm).hom))
theorem lieBase_naturality (h : IsGrpPullback G' G f φ) (h' : IsGrpPullback H' H f ψ)
    (a : G ⟶ H) (a' : G' ⟶ H') [IsMonHom a] [IsMonHom a'] (w : a'.left ≫ ψ = φ ≫ a.left) :
    (Scheme.Modules.pullback f).map (lieMap a) ≫ lieBase h' = lieBase h ≫ lieMap a' := by
  have e : inv (omegaBase h') ≫ (Scheme.Modules.pullback f).map (omegaMap a) =
      omegaMap a' ≫ inv (omegaBase h) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← omegaBase_naturality h h' a a' w, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have := congrArg (theta f (omega G) ≫ dualMap ·) e
  simp only [dualMap_comp] at this
  rw [← Category.assoc, ← DualPull.theta_naturality] at this
  exact this
end Base
section DualIm
variable {O : Type} [CommRing O] {F : S.Modules} (ρ : O →+* End F) (σ : O →+* Γ(S, ⊤)) {g r : ℕ}
def dualImι : eigenIm (dualAct ρ) σ ⟶ dual (eigen ρ σ) :=
  eigenImι (dualAct ρ) σ ≫ dualMap (eigenMap σ (isEquivariant_toBidual ρ))
@[reassoc] theorem eigenImπ_dualImι :
    eigenImπ (dualAct ρ) σ ≫ dualImι ρ σ = dualMap (eigenι ρ σ) := by
  rw [dualImι, eigenImπ_ι_assoc, eigenEval, Category.assoc, ← dualMap_comp, eigenMap_ι,
    dualMap_comp, toBidual_dual_comp_dualMap_assoc]
end DualIm
section Act
variable {O : Type} [CommRing O] {G H : Over S} [GrpObj G] [GrpObj H] [QuasiSeparated G.hom]
  [QuasiSeparated H.hom] (i : OAct O G) (σ : O →+* Γ(S, ⊤))
def omegaAct : O →+* End (omega G) :=
  RingHom.mk' (α := O) (β := End (omega G))
    { toFun a := @omegaMap _ _ _ _ _ (i.act a) (i.hom a)
      map_one' := cotMap_id i.one _
      map_mul' a b := (cotMap_comp _ _ (i.mul a b).symm _).symm }
    fun a b => by
      have := i.hom a
      have := i.hom b
      have : IsMonHom (i.act a * i.act b) := i.add a b ▸ i.hom _
      exact (@omegaMap_congr _ _ _ _ _ _ _ (i.hom _) _ (i.add a b)).trans (omegaMap_mul _ _)
def lieAct : O →+* End (Lie G) := dualAct (omegaAct i)
def omegaConjAct (c : O →+* O) : O →+* End (omega G) := (omegaAct i).comp c
abbrev lieSub : S.Modules := eigen (lieAct i) σ
abbrev lieQuot : S.Modules := eigenQuot (lieAct i) σ
abbrev omegaSub : S.Modules := eigen (omegaAct i) σ
abbrev omegaQuot : S.Modules := eigenQuot (omegaAct i) σ
def dualOmegaQuotIso : dual (omegaQuot i σ) ≅ lieSub i σ := dualQuotIso (omegaAct i) σ
theorem isEquivariant_omegaIsoDualLie {g : ℕ} (h : IsVB (omega G) g) :
    IsEquivariant (omegaAct i) (dualAct (lieAct i)) (omegaIsoDualLie h).hom :=
  isEquivariant_toBidual _
def omegaSubIso {g : ℕ} (h : IsVB (omega G) g) : omegaSub i σ ≅ dual (lieQuot i σ) :=
  eigenIso σ (isEquivariant_omegaIsoDualLie i h) ≪≫ (dualQuotIso (lieAct i) σ).symm
def omegaSubIsoDualLieSub {g : ℕ} (h : IsVB (omega G) g)
    [IsIso (eigenι (lieAct i) σ ≫ eigenπ (lieAct i) σ)] : omegaSub i σ ≅ dual (lieSub i σ) :=
  omegaSubIso i σ h ≪≫ dualIso (asIso (eigenι (lieAct i) σ ≫ eigenπ (lieAct i) σ))
def omegaConjSubIso {c : O →+* O} (hc : Function.Involutive c) :
    eigen (omegaConjAct i c) σ ≅ omegaSub i (σ.comp c) := eigenConjIso (omegaAct i) σ hc
def omegaConjQuotIso {c : O →+* O} (hc : Function.Involutive c) :
    eigenQuot (omegaConjAct i c) σ ≅ omegaQuot i (σ.comp c) := eigenQuotConjIso (omegaAct i) σ hc
def omegaSubIsoOfSplit {k κ : Type} [Field k] [Algebra k Γ(S, ⊤)] [Fintype κ]
    {τ : κ → (O →+* k)} (hτ : IsSplitBy τ) {g : ℕ} (h : IsVB (omega G) g) (j : κ) :
    omegaSub i (scal S (τ j)) ≅ dual (lieSub i (scal S (τ j))) :=
  @omegaSubIsoDualLieSub _ _ _ _ _ _ i _ _ h (by classical exact hτ.isIso_eigenι_eigenπ (lieAct i) j)
def omegaConjSubIsoOfSplit {k κ : Type} [Field k] [Algebra k Γ(S, ⊤)] [Fintype κ]
    {τ : κ → (O →+* k)} (hτ : IsSplitBy τ) {g : ℕ} (h : IsVB (omega G) g) {c : O →+* O}
    (hc : Function.Involutive c) (j : κ) :
    eigen (omegaConjAct i c) (scal S (τ j)) ≅ dual (lieSub i (scal S ((τ j).comp c))) :=
  omegaConjSubIso i _ hc ≪≫ @omegaSubIsoDualLieSub _ _ _ _ _ _ i _ _ h (by
    classical
    obtain ⟨j', e⟩ := hτ.exists_eq ((τ j).comp c)
    have := hτ.isIso_eigenι_eigenπ (lieAct i) j'
    rwa [e] at this)
abbrev lieIm : S.Modules := eigenIm (lieAct i) σ
abbrev omegaIm : S.Modules := eigenIm (omegaAct i) σ
def omegaImι : omegaIm i σ ⟶ dual (lieSub i σ) := eigenImι (omegaAct i) σ
instance mono_omegaImι : Mono (omegaImι i σ) := mono_eigenImι _ _
@[reassoc] theorem eigenImπ_omegaImι : eigenImπ (omegaAct i) σ ≫ omegaImι i σ =
    cartierDualToBidual (omega G) ≫ dualMap (eigenι (lieAct i) σ) := by
  have h := eigenImπ_ι (omegaAct i) σ
  rw [eigenEval] at h
  exact eq_of_heq (.trans (heq_comp (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))
    (.trans (heq_of_eq h) (heq_comp (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))))
def omegaImIso {r : ℕ} (h : IsVB (omegaIm i σ) r) : omegaIm i σ ≅ dual (lieSub i σ) :=
  @asIso _ _ _ _ (omegaImι i σ) (isIso_eigenImι _ _ h)
def dualOmegaImIso : dual (omegaIm i σ) ≅ lieSub i σ := dualImIso (omegaAct i) σ
@[reassoc] theorem dualOmegaImIso_hom_ι :
    (dualOmegaImIso i σ).hom ≫ eigenι (lieAct i) σ = dualMap (eigenImπ (omegaAct i) σ) :=
  dualImIso_hom_ι (omegaAct i) σ
def omegaSubIsoDualLieIm {g : ℕ} (h : IsVB (omega G) g) : omegaSub i σ ≅ dual (lieIm i σ) :=
  eigenIso σ (isEquivariant_omegaIsoDualLie i h) ≪≫ (dualImIso (lieAct i) σ).symm
def lieImι : lieIm i σ ⟶ dual (omegaSub i σ) := dualImι (omegaAct i) σ
@[reassoc] theorem eigenImπ_lieImι :
    eigenImπ (lieAct i) σ ≫ lieImι i σ = dualMap (eigenι (omegaAct i) σ) :=
  eigenImπ_dualImι (omegaAct i) σ
def omegaConjImIso {c : O →+* O} (hc : Function.Involutive c) :
    eigenIm (omegaConjAct i c) σ ≅ omegaIm i (σ.comp c) := eigenImConjIso (omegaAct i) σ hc
def omegaConjImIsoDualLieSub {c : O →+* O} (hc : Function.Involutive c) {r : ℕ}
    (h : IsVB (eigenIm (omegaConjAct i c) σ) r) :
    eigenIm (omegaConjAct i c) σ ≅ dual (lieSub i (σ.comp c)) :=
  omegaConjImIso i σ hc ≪≫ omegaImIso i _ (h.of_iso (omegaConjImIso i σ hc))
def dualOmegaConjImIso {c : O →+* O} (hc : Function.Involutive c) :
    dual (eigenIm (omegaConjAct i c) σ) ≅ lieSub i (σ.comp c) :=
  dualIso (omegaConjImIso i σ hc).symm ≪≫ dualOmegaImIso i _
variable {i}
variable {G' : Over S'} [GrpObj G'] [QuasiSeparated G'.hom] {i' : OAct O G'} {f : S' ⟶ S}
  {φ : G'.left ⟶ G.left} (h : IsGrpPullback G' G f φ)
  (w : ∀ a, (i'.act a).left ≫ φ = φ ≫ (i.act a).left)
include w
theorem isEquivariant_omegaBase :
    IsEquivariant (pullAct (omegaAct i) f) (omegaAct i') (omegaBase h) := fun a =>
  have := i.hom a
  have := i'.hom a
  omegaBase_naturality h h _ _ (w a)
theorem isEquivariant_lieBase : IsEquivariant (pullAct (lieAct i) f) (lieAct i') (lieBase h) :=
  fun a =>
  have := i.hom a
  have := i'.hom a
  lieBase_naturality h h _ _ (w a)
def omegaQuotBaseIso : (Scheme.Modules.pullback f).obj (omegaQuot i σ) ≅
    omegaQuot i' (f.appTop.hom.comp σ) :=
  (pullbackQuotIso (omegaAct i) σ f).symm ≪≫
    eigenQuotIso _ (φ := asIso (omegaBase h)) (isEquivariant_omegaBase h w)
def lieQuotBaseIso {g : ℕ} (hg : IsVB (omega G) g) :
    (Scheme.Modules.pullback f).obj (lieQuot i σ) ≅ lieQuot i' (f.appTop.hom.comp σ) :=
  (pullbackQuotIso (lieAct i) σ f).symm ≪≫ eigenQuotIso _
    (φ := @asIso _ _ _ _ (lieBase h) (isIso_lieBase h hg)) (isEquivariant_lieBase h w)
def omegaSubBase : (Scheme.Modules.pullback f).obj (omegaSub i σ) ⟶
    omegaSub i' (f.appTop.hom.comp σ) :=
  pullbackEigenHom (omegaAct i) σ f ≫ eigenMap _ (isEquivariant_omegaBase h w)
def lieSubBase : (Scheme.Modules.pullback f).obj (lieSub i σ) ⟶ lieSub i' (f.appTop.hom.comp σ) :=
  pullbackEigenHom (lieAct i) σ f ≫ eigenMap _ (isEquivariant_lieBase h w)
section ImBase
variable {σ} {g : ℕ} (hg : IsVB (omega G) g) {D : Γ(S, ⊤)} (hf : IsRegularFn (f.appTop D))
section
variable {ε : omega G ⟶ omega G} (hε : IsEigenProj (omegaAct i) σ ε D)
def omegaImBase : (Scheme.Modules.pullback f).obj (omegaIm i σ) ⟶
    omegaIm i' (f.appTop.hom.comp σ) :=
  haveI := mono_toBidual_of_isVectorBundle hg
  hε.pullbackImHom f hf ≫ eigenImMap _ (isEquivariant_omegaBase h w)
@[reassoc] theorem map_eigenImπ_omegaImBase :
    (Scheme.Modules.pullback f).map (eigenImπ _ σ) ≫ omegaImBase h w hg hf hε =
      omegaBase h ≫ eigenImπ _ _ := by
  simp [omegaImBase]
instance epi_omegaImBase : Epi (omegaImBase h w hg hf hε) :=
  epi_of_epi_fac (map_eigenImπ_omegaImBase h w hg hf hε)
end
section
variable {ε : Lie G ⟶ Lie G} (hε : IsEigenProj (lieAct i) σ ε D)
def lieImBase : (Scheme.Modules.pullback f).obj (lieIm i σ) ⟶ lieIm i' (f.appTop.hom.comp σ) :=
  hε.pullbackImHom f hf ≫ eigenImMap _ (isEquivariant_lieBase h w)
@[reassoc] theorem map_eigenImπ_lieImBase :
    (Scheme.Modules.pullback f).map (eigenImπ _ σ) ≫ lieImBase h w hf hε =
      lieBase h ≫ eigenImπ _ _ := by
  simp [lieImBase]
include hg
end
end ImBase
end Act
section Affine
open ReciprocityTheory.ChartRestriction.G.Pdiv
variable (O : Type) [CommRing O]
def epsZero : 𝟙_ (Over (Sp O)) ⟶ specO O (DualNumber O) :=
  Over.homMk (spMap (TrivSqZeroExt.fstHom O O O).toRingHom) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1)
instance : IsAffineHom (specO O (DualNumber O)).hom :=
  inferInstanceAs (IsAffineHom (Spec.map _))
def epsFn : Γ((specO O (DualNumber O)).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (DualNumber O))).inv DualNumber.eps
abbrev cst : O →+* Γ(Sp O, ⊤) := (Scheme.ΓSpecIso (.of O)).inv.hom
def epsCotEquiv : AugCot (TrivSqZeroExt.fstHom O O O) ≃ₗ[O] O :=
  LinearEquiv.ofLinear
    (AugCot.lift _ (TrivSqZeroExt.sndHom O O) fun a b => by simp [mul_comm])
    (LinearMap.toSpanSingleton O _ (AugCot.d _ DualNumber.eps)) (by ext; simp)
    (AugCot.hom_ext fun a => by
      conv_rhs => rw [← a.inl_fst_add_inr_snd_eq, DualNumber.inr_eq_smul_eps]
      have : AugCot.d (TrivSqZeroExt.fstHom O O O) (.inl a.fst) = 0 := AugCot.d_algebraMap _ a.fst
      simp [this])
theorem isFrame_d_eps :
    IsFrame fun _ : Fin 1 => d (sec_hom (epsZero O)) (le_preimage_top _ ⊤) (epsFn O) :=
  isFrame_d_Spec (R := .of O) (A := .of (DualNumber O)) (TrivSqZeroExt.fstHom O O O) _ rfl rfl
    ((Module.Basis.singleton (Fin 1) O).map (epsCotEquiv O).symm) (fun _ => DualNumber.eps)
    fun _ => by simp [epsCotEquiv]
def epsIso : conormal (sec (epsZero O)) ≅ structureModule (Sp O) :=
  (isFrame_d_eps O).iso (isFrame_one ⊤)
variable {O}
theorem epsZero_dualScale (a : O) : epsZero O ≫ ptMap (dualScale a) = epsZero O := by
  ext1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext x <;> simp [dualScale]
theorem cotMap_dualScale (a : O) :
    cotMap (ptMap (dualScale a)) (epsZero_dualScale a) = smulHom _ (cst O a) :=
  hom_ext_of_isFrame (isFrame_d_eps O) fun _ => by
    have e₁ : (ptMap (dualScale a)).left.appLE ⊤ ⊤ (le_preimage_top _ _) (epsFn O) =
        (specO O (DualNumber O)).hom.appLE ⊤ ⊤ (le_preimage_top _ _) (cst O a) * epsFn O := by
      refine congr($(Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (dualScale a).toRingHom)) DualNumber.eps).symm.trans ?_
      refine .trans ?_ (congrArg (· * epsFn O) congr($(Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (algebraMap O (DualNumber O)))) a))
      refine .trans (congrArg (Scheme.ΓSpecIso (.of (DualNumber O))).inv.hom ?_) (map_mul _
        (algebraMap O _ a) DualNumber.eps)
      change dualScale a DualNumber.eps = _
      ext <;> simp [dualScale, TrivSqZeroExt.algebraMap_eq_inl]
    rw [cotMap_d _ _ _ (le_preimage_top _ _) (le_preimage_top _ _), e₁, d_mul, d_base, smul_zero, add_zero,
      appLE_base (sec_hom _) _ _ le_rfl]
    rfl
variable {G H : Over (Sp O)} [GrpObj G] [GrpObj H]
theorem epsZero_comp (x : LieG G) : epsZero O ≫ x.1 = η := by
  have h : (toUnit (specO O O)).left = 𝟙 (Sp O) := by
    rw [Over.toUnit_left]
    exact Spec.map_id _
  have h' := congrArg (·.left) x.2
  simp only [Over.comp_left, h] at h'
  ext1
  exact h'.trans (Category.id_comp _)
def tangent (x : LieG G) : Γ(Lie G, ⊤) :=
  (homGlobalEquiv _ _).symm (cotMap x.1 (epsZero_comp x) ≫ (epsIso O).hom)
theorem tangent_mul [QuasiSeparated G.hom] (x y : LieG G) (h) :
    tangent ⟨x.1 * y.1, h⟩ = tangent x + tangent y := by
  have e := cotMap_mul (epsZero_comp x) (epsZero_comp y) (epsZero_comp ⟨_, h⟩)
  refine dual_ext fun W _ s => ?_
  exact (congr((epsIso O).hom.app W (($e).app W s))).trans (map_add _ _ _)
theorem tangent_scale (a : O) (x : LieG G) (h) :
    tangent ⟨ptMap (dualScale a) ≫ x.1, h⟩ = cst O a • tangent x := by
  have e := cotMap_comp (epsZero_comp x) (epsZero_dualScale a) rfl (epsZero_comp ⟨_, h⟩)
  rw [cotMap_dualScale] at e
  refine dual_ext fun W _ s => ?_
  exact (congr((epsIso O).hom.app W (($e).app W s))).symm.trans ((epsIso O).hom.app_smul _ _)
variable (G) in

def toOmega [QuasiSeparated G.hom] : Γ(omega G, ⊤) →+ Pdiv.omega G :=
  AddMonoidHom.mk' (fun w => ⟨fun x => (Scheme.ΓSpecIso (.of O)).hom (dualApp (tangent x) le_top w),
    fun x y h => by simp only [tangent_mul, dualApp_add, LinearMap.add_apply, map_add],
    fun a x h => by
      simp only [tangent_scale, dualApp_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, resG_self,
        Iso.inv_hom_id_apply]⟩)
    fun _ _ => Subtype.ext (funext fun x => by simp only [map_add]; rfl)
end Affine
section Torus
open AddMonoidAlgebra (single)
variable (S) (X Y : Type) [AddCommGroup X] [AddCommGroup Y]
def dlogChar : X →+ Γ(omega (splitTorus S X), ⊤) :=
  AddMonoidHom.mk' (fun a => dUnit _ (le_preimage_top _ _) (Rosenlicht.chi X a)) fun a b => by
    have h (c : X) : (unitSec (splitTorus S X)).appLE ⊤ ⊤ (le_preimage_top _ _) (Rosenlicht.chi X c) = 1 :=
      (appLE_top _ _).trans ((SplitTorus.val_eq η c).symm.trans
        (MonObj.one_eq_one (splitTorus S X) ▸ SplitTorus.val_one c))
    rw [← SplitTorus.val_id, SplitTorus.val_add, SplitTorus.val_id, SplitTorus.val_id, dUnit_mul,
      h, h, one_smul, one_smul, add_comm]
variable {X Y} in

theorem omegaMap_dlogChar (u : Y →+ X) (b : Y) :
    (omegaMap (SplitTorus.torusMap S u)).app ⊤ (dlogChar S Y b) = dlogChar S X (u b) :=
  (omegaMap_dUnit _ (le_preimage_top _ _) (le_preimage_top _ _) (le_preimage_top _ _) _).trans
    (congrArg _ ((appLE_top _ _).trans (SplitTorus.torusMap_appTop_chi u b)))
variable {X} {κ : Type} [Fintype κ] (b : Module.Basis κ ℤ X)
theorem exists_basis_augCot (R : Type) [CommRing R] :
    ∃ c : Module.Basis κ R (AugCot (Bialgebra.counitAlgHom R (AddMonoidAlgebra R X))),
      ∀ i, c i = AugCot.d _ (single (b i) 1) := by
  classical
  let ε := Bialgebra.counitAlgHom R (AddMonoidAlgebra R X)
  have hε (x : X) : ε (single x 1) = 1 := by simp [ε]
  let δ : X →+ AugCot ε := AddMonoidHom.mk' (fun x => AugCot.d ε (single x 1)) fun x y => by
    rw [← _root_.mul_one (1 : R), ← AddMonoidAlgebra.single_mul_single, AugCot.d_mul, hε, hε]
    simp [add_comm]
  let D (i : κ) : AddMonoidAlgebra R X →ₗ[R] R :=
    (AddMonoidAlgebra.basis X R).constr R fun x => (b.repr x i : R)
  have hD (i : κ) (x : X) : D i (single x 1) = b.repr x i := Module.Basis.constr_basis _ _ _ x
  have hmul (i : κ) (x y : AddMonoidAlgebra R X) : D i (x * y) = ε x • D i y + ε y • D i x := by
    have : (LinearMap.mul R _).compr₂ (D i) = (LinearMap.lsmul R R).compl₁₂ ε.toLinearMap (D i) +
        ((LinearMap.lsmul R R).compl₁₂ ε.toLinearMap (D i)).flip :=
      (AddMonoidAlgebra.basis X R).ext fun x => (AddMonoidAlgebra.basis X R).ext fun y => by
        simp [AddMonoidAlgebra.single_mul_single, hD, hε, add_comm]
    exact congr($this x y)
  refine ⟨.mk (v := fun i => δ (b i)) (LinearIndependent.of_pairwise_dual_eq_zero_one _
    (fun i => AugCot.lift ε (D i) (hmul i)) (fun i j h => ?_) fun i => ?_) fun w _ => ?_,
    fun i => Module.Basis.mk_apply _ _ i⟩
  · simp [δ, hD, h.symm]
  · simp [δ, hD]
  · obtain ⟨a, rfl⟩ := AugCot.d_surjective ε w
    rw [← (AddMonoidAlgebra.basis X R).linearCombination_repr a, Finsupp.linearCombination_apply,
      map_finsuppSum]
    refine Submodule.sum_mem _ fun x _ => ?_
    beta_reduce
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    change δ x ∈ _
    rw [← b.sum_repr x, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_zsmul]
      exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
theorem isFrame_dlogChar : IsFrame fun i => dlogChar S X (b i) := by
  obtain ⟨c, hc⟩ := exists_basis_augCot b ZU
  have : IsAffineHom (splitTorusAff ZU X).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have h₁ : unitSec (splitTorusAff ZU X) = Spec.map (CommRingCat.ofHom
      (Bialgebra.counitAlgHom ZU (torusRing ZU X)).toRingHom) :=
    one_spec_asOver_spec_left (R := ZU) (A := torusRing ZU X)
  have h₀ := isFrame_d_Spec (R := ZU) (A := torusRing ZU X) _ (sec_hom η[splitTorusAff ZU X]) rfl
    h₁ c _ hc
  have h : IsGrpPullback (splitTorus S X) _ _ _ := isGrpPullback_pullback (splitTorusAff ZU X) (toZ S)
  have e (i : κ) := (omegaBase_dUnit h (le_preimage_top _ ⊤) (le_refl _) (le_preimage_top _ _)
    (le_preimage_top _ _) ((Scheme.ΓSpecIso (torusRing ZU X)).inv (single (b i) 1))).trans
    (congrArg (dUnit _ _) ((appLE_top _ _).trans (SplitTorus.chi_eq X (b i)).symm))
  have := isIso_omegaBase h
  have := (IsFrame.pullback (F := omega (splitTorusAff ZU X)) h₀ (toZ S)).map_iso (omegaBase h)
  exact (funext e) ▸ this
def omegaTorusIso : omega (splitTorus S X) ≅ QCoh.freeModule S κ :=
  (isFrame_dlogChar S b).iso (isFrame_freeFrame S κ)
theorem isFrame_Gm : IsFrame fun _ : Fin 1 => dlogChar S (ULift ℤ) (ULift.up 1) := by
  convert isFrame_dlogChar S ((Module.Basis.singleton (Fin 1) ℤ).map ULift.moduleEquiv.symm)
    using 3 with i
  simp
def omegaGmIso : omega (Gm S) ≅ structureModule S := (isFrame_Gm S).iso (isFrame_one ⊤)
def lieGmIso : Lie (Gm S) ≅ structureModule S := (isFrame_Gm S).dual.iso (isFrame_one ⊤)
theorem isVB_Gm : IsSemiAbelian (Gm S) ∧ IsVB (omega (Gm S)) 1 ∧ IsVB (Lie (Gm S)) 1 :=
  ⟨inferInstance, (isFrame_Gm S).isVB, (isFrame_Gm S).isVB.dual⟩
end Torus
section Examples
variable {G : Over S} [GrpObj G] [QuasiSeparated G.hom]
theorem actsThrough_omegaAct_int (i : OAct ℤ G) : ActsThrough (omegaAct i) (Int.castRingHom _) :=
  fun a => congr($(RingHom.ext_int (omegaAct i) (scalarAct _ (Int.castRingHom _))) a)
theorem actsThrough_lieAct_int (i : OAct ℤ G) : ActsThrough (lieAct i) (Int.castRingHom _) :=
  (actsThrough_omegaAct_int i).dual
example : (omegaMap (SplitTorus.torusMap S (-AddMonoidHom.id (ULift ℤ)))).app ⊤
    (dlogChar S _ (ULift.up 1)) = -dlogChar S _ (ULift.up 1) :=
  (omegaMap_dlogChar S _ _).trans (map_neg _ _)
example : let i := Serre.comapAct (Serre.intAct (Gm S)) (RingHom.fst ℤ ℤ)
    IsVB (lieSub i ((Int.castRingHom _).comp (RingHom.fst ℤ ℤ))) 1 ∧
      IsVB (eigen (omegaConjAct i (RingEquiv.prodComm (R := ℤ) (S := ℤ)))
        ((Int.castRingHom _).comp (RingHom.snd ℤ ℤ))) 1 := by
  intro i
  have h₁ : ActsThrough (lieAct i) ((Int.castRingHom _).comp (RingHom.fst ℤ ℤ)) := fun a =>
    actsThrough_lieAct_int (Serre.intAct (Gm S)) a.1
  have h₂ : ActsThrough (omegaConjAct i (RingEquiv.prodComm (R := ℤ) (S := ℤ)))
      ((Int.castRingHom _).comp (RingHom.snd ℤ ℤ)) := fun a =>
    actsThrough_omegaAct_int (Serre.intAct (Gm S)) a.2
  have := h₁.isIso_eigenι
  have := h₂.isIso_eigenι
  exact ⟨(isVB_Gm S).2.2.of_iso (asIso (eigenι _ _)).symm,
    (isVB_Gm S).2.1.of_iso (asIso (eigenι _ _)).symm⟩
example [Nonempty S] : ¬IsZero (omega (Gm S)) := fun h =>
  one_ne_zero ((isVB_Gm S).2.1.rank_unique (isVB_zero_iff.2 h))
example : IsVB (omegaIm (Serre.intAct (Gm S)) (Int.castRingHom _)) 1 ∧
    IsVB (lieIm (Serre.intAct (Gm S)) (Int.castRingHom _)) 1 :=
  have := mono_toBidual_of_isVectorBundle (isVB_Gm S).2.1
  have := isIso_eigenImπ_of_actsThrough (actsThrough_omegaAct_int (Serre.intAct (Gm S)))
  have := isIso_eigenImπ_of_actsThrough (actsThrough_lieAct_int (Serre.intAct (Gm S)))
  ⟨(isVB_Gm S).2.1.of_iso (asIso (eigenImπ _ _)), (isVB_Gm S).2.2.of_iso (asIso (eigenImπ _ _))⟩
example (h : IsRegularFn (2 : Γ(S, ⊤))) (f : S' ⟶ S) [Nonempty S'] (h' : (2 : Γ(S', ⊤)) = 0) :
    let i := Serre.comapAct (Serre.intAct (Gm S)) (Polynomial.evalRingHom 2)
    IsZero (omegaIm i (zeroChar S)) ∧ ¬IsZero (omegaQuot i (zeroChar S)) := by
  intro i
  have h₁ : ActsThrough (omegaAct i) ((Int.castRingHom _).comp (Polynomial.evalRingHom 2)) :=
    fun a => actsThrough_omegaAct_int (Serre.intAct (Gm S)) (a.eval 2)
  refine ⟨isZero_eigenIm_of_actsThrough h₁ (a := .X) (by simpa [zeroChar] using h), fun h₀ => ?_⟩
  have h₂ := h₁.pullback f
  rw [show f.appTop.hom.comp ((Int.castRingHom _).comp (Polynomial.evalRingHom 2)) =
    f.appTop.hom.comp (zeroChar S) from Polynomial.ringHom_ext' (RingHom.ext_int _ _)
      (by simpa [zeroChar, map_ofNat] using h')] at h₂
  have := isIso_eigenπ_of_actsThrough h₂
  exact one_ne_zero (((isVB_Gm S).2.1.pullback f).rank_unique (((isVB_zero_iff.2 h₀).pullback f).of_iso
    (asIso (eigenπ _ _) ≪≫ pullbackQuotIso _ _ f).symm))
end Examples
end GlobalTheory.LieVB


