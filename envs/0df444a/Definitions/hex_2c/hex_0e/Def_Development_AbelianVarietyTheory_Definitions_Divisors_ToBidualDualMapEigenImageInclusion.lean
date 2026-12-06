-- Prove2me | Definitions.hex_2c.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualDualMapEigenImageInclusion
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualDualMapEigenImageInclusion
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T18:49:56.686599+00:00
-- url     : https://prove2.me/theorems/2c0e3d0e-9fa9-563d-b10f-98f6be71659c
-- title:
--   To Bidual Dual Map Eigen Image Inclusion
-- statement:
--   Definitions and structural lemmas for To Bidual Dual Map Eigen Image Inclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ToBidualDualMapEigenImageInclusion.lean

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEquivariantToBidual
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_Cartier_isRegularFn_of_ne_zero
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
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
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_81.hex_a2.Thm_GlobalTheory_VB_IsTorsionFree_eq_zero_of_smul
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_0b.hex_16.Thm_GlobalTheory_VB_IsVB_isIso_toBidual_of_local_frames
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_14.hex_4d.Thm_GlobalTheory_VB_IsVB_rank_unique
import Theorems.hex_9c.hex_5c.Thm_GlobalTheory_VB_isFrame_one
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
import Theorems.hex_d8.hex_2a.Thm_GlobalTheory_smulHom_eq_smul_id
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_d4.hex_1d.Thm_P2M_GlobalTheory_LieVB_dualQuotIso_hom___424edabed16b
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_6c.hex_31.Thm_P2M_GlobalTheory_VB_act_eigen__1885f523ea48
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC structureModule)
open GlobalTheory.VB
namespace GlobalTheory.LieVB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {O : Type} [CommRing O]
variable (F) in

@[reassoc (attr := simp)] theorem toBidual_dual_comp_dualMap :
    cartierDualToBidual (dual F) ≫ dualMap (cartierDualToBidual F) = 𝟙 _ := by
  ext V l : 3
  exact dual_ext fun W h s => congrArg (dualApp l h) (resM_self _ s)
instance mono_toBidual_dual : Mono (cartierDualToBidual (dual F)) :=
  mono_of_mono_fac (toBidual_dual_comp_dualMap F)
theorem mono_toBidual_of_mono (i : G ⟶ F) [Mono i] [Mono (cartierDualToBidual F)] : Mono (cartierDualToBidual G) :=
  mono_of_mono_fac (toBidual_naturality_dualSheafTranspose i).symm
theorem mono_toBidual_of_isVectorBundle {r : ℕ} (h : IsVB F r) : Mono (cartierDualToBidual F) :=
  have := h.isIso_toBidual_of_local_frames
  inferInstance
def IsRegularFn (D : Γ(X, ⊤)) : Prop :=
  ∀ (V : X.Opens) (a : Γ(X, V)), resG X (le_top : V ≤ ⊤) D * a = 0 → a = 0
theorem isRegularFn_of_ne_zero [IsIntegral X] {D : Γ(X, ⊤)} (h : D ≠ 0) : IsRegularFn D := by
  intro V a e
  rcases eq_or_ne V ⊥ with rfl | hV
  · exact Subsingleton.elim _ _
  · obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 hV
    have : Nonempty V := ⟨⟨x, hx⟩⟩
    refine (mul_eq_zero.1 e).resolve_left fun h0 => h ?_
    exact map_injective_of_isIntegral X (homOfLE le_top) (h0.trans (map_zero _).symm)
theorem IsRegularFn.eq_zero_of_smul {D : Γ(X, ⊤)} (h : IsRegularFn D) [Mono (cartierDualToBidual F)]
    {V : X.Opens} {s : Γ(F, V)} (e : resG X (le_top : V ≤ ⊤) D • s = 0) : s = 0 := by
  refine QCoh.injective_app_of_mono (cartierDualToBidual F) V (Eq.trans ?_ (map_zero _).symm)
  refine dual_ext fun W hW l => h W _ ?_
  have := congrArg (fun t => dualApp l le_rfl (resM F hW t)) e
  simp only [resM_smul, map_smul, resG_resG, map_zero] at this
  exact this
theorem IsRegularFn.hom_eq_zero {D : Γ(X, ⊤)} (h : IsRegularFn D) [Mono (cartierDualToBidual F)]
    {φ : G ⟶ F} (e : D • φ = 0) : φ = 0 := by
  ext V s : 3
  exact h.eq_zero_of_smul congr(($e).app V s)
section Im
variable (ρ : O →+* End F) (σ : O →+* Γ(X, ⊤))
def eigenEval : F ⟶ dual (eigen (dualAct ρ) σ) := cartierDualToBidual F ≫ dualMap (eigenι (dualAct ρ) σ)
theorem eigenEval_eq : eigenEval ρ σ =
    eigenπ ρ σ ≫ cartierDualToBidual _ ≫ dualMap (dualQuotIso ρ σ).inv := by
  rw [toBidual_naturality_dualSheafTranspose_assoc, ← dualMap_comp, ← dualQuotIso_hom_ι, Iso.inv_hom_id_assoc,
    eigenEval]
def eigenIm : X.Modules := image (eigenEval ρ σ)
def eigenImπ : F ⟶ eigenIm ρ σ := factorThruImage _
def eigenImι : eigenIm ρ σ ⟶ dual (eigen (dualAct ρ) σ) := image.ι _
instance epi_eigenImπ : Epi (eigenImπ ρ σ) := inferInstanceAs (Epi (factorThruImage _))
instance mono_eigenImι : Mono (eigenImι ρ σ) := inferInstanceAs (Mono (image.ι _))
@[reassoc (attr := simp)] theorem eigenImπ_ι : eigenImπ ρ σ ≫ eigenImι ρ σ = eigenEval ρ σ :=
  image.fac _
instance mono_toBidual_eigenImage : Mono (cartierDualToBidual (eigenIm ρ σ)) :=
  mono_toBidual_of_mono (eigenImι ρ σ)
theorem act_eigenImπ (a : O) : act ρ a ≫ eigenImπ ρ σ = σ a • eigenImπ ρ σ := by
  rw [← cancel_mono (eigenImι ρ σ), Category.assoc, Linear.smul_comp, eigenImπ_ι, eigenEval_eq,
    ← Category.assoc, act_eigenπ, Linear.smul_comp]
def quotToIm : eigenQuot ρ σ ⟶ eigenIm ρ σ := eigenDesc (eigenImπ ρ σ) (act_eigenImπ ρ σ)
@[reassoc (attr := simp)] theorem eigenπ_quotToIm : eigenπ ρ σ ≫ quotToIm ρ σ = eigenImπ ρ σ :=
  eigenπ_desc _ _ _ _
instance epi_quotToIm : Epi (quotToIm ρ σ) := epi_of_epi_fac (eigenπ_quotToIm ρ σ)
@[reassoc] theorem quotToIm_ι : quotToIm ρ σ ≫ eigenImι ρ σ =
    cartierDualToBidual _ ≫ dualMap (dualQuotIso ρ σ).inv := by
  rw [← cancel_epi (eigenπ ρ σ), eigenπ_quotToIm_assoc, eigenImπ_ι, eigenEval_eq]
variable {ρ σ}
theorem comp_eq_zero_of_comp_eigenImπ [Mono (cartierDualToBidual G)] {φ : F ⟶ G}
    (h : ∀ a, act ρ a ≫ φ = σ a • φ) {k : H ⟶ F} (hk : k ≫ eigenImπ ρ σ = 0) : k ≫ φ = 0 := by
  have h' (a : O) : dualMap φ ≫ act (dualAct ρ) a = σ a • dualMap φ := by
    rw [act_dualAct, ← dualMap_comp, h, dualMap_smul]
  rw [← cancel_mono (cartierDualToBidual G), Category.assoc, toBidual_naturality_dualSheafTranspose, ← eigenLift_ι _ _ _ h',
    dualMap_comp, zero_comp, ← Category.assoc (cartierDualToBidual F), ← eigenEval, ← eigenImπ_ι,
    Category.assoc, reassoc_of% hk, zero_comp]
def eigenImDesc [Mono (cartierDualToBidual G)] (φ : F ⟶ G) (h : ∀ a, act ρ a ≫ φ = σ a • φ) :
    eigenIm ρ σ ⟶ G :=
  Abelian.epiDesc (eigenImπ ρ σ) φ (comp_eq_zero_of_comp_eigenImπ h (kernel.condition _))
@[reassoc (attr := simp)] theorem eigenImπ_desc [Mono (cartierDualToBidual G)] (φ : F ⟶ G)
    (h : ∀ a, act ρ a ≫ φ = σ a • φ) : eigenImπ ρ σ ≫ eigenImDesc φ h = φ :=
  Abelian.comp_epiDesc _ _ _
variable {ρ' : O →+* End G} (σ)
def eigenImMap {φ : F ⟶ G} (h : IsEquivariant ρ ρ' φ) : eigenIm ρ σ ⟶ eigenIm ρ' σ :=
  eigenImDesc (φ ≫ eigenImπ ρ' σ) fun a => by
    rw [← Category.assoc, h a, Category.assoc, act_eigenImπ, Linear.comp_smul]
@[reassoc (attr := simp)] theorem eigenImπ_eigenImMap {φ : F ⟶ G} (h : IsEquivariant ρ ρ' φ) :
    eigenImπ ρ σ ≫ eigenImMap σ h = φ ≫ eigenImπ ρ' σ := eigenImπ_desc _ _
@[reassoc] theorem quotToIm_eigenImMap {φ : F ⟶ G} (h : IsEquivariant ρ ρ' φ) :
    quotToIm ρ σ ≫ eigenImMap σ h = eigenQuotMap σ h ≫ quotToIm ρ' σ := by
  rw [← cancel_epi (eigenπ ρ σ)]; simp
@[reassoc] theorem eigenImMap_ι {φ : F ⟶ G} (h : IsEquivariant ρ ρ' φ) :
    eigenImMap σ h ≫ eigenImι ρ' σ = eigenImι ρ σ ≫ dualMap (eigenMap σ h.dual) := by
  rw [← cancel_epi (eigenImπ ρ σ), eigenImπ_eigenImMap_assoc, eigenImπ_ι, eigenImπ_ι_assoc,
    eigenEval, eigenEval, toBidual_naturality_dualSheafTranspose_assoc, Category.assoc, ← dualMap_comp, ← dualMap_comp,
    eigenMap_ι]
instance epi_eigenImMap {φ : F ⟶ G} [Epi φ] (h : IsEquivariant ρ ρ' φ) : Epi (eigenImMap σ h) :=
  epi_of_epi_fac (eigenImπ_eigenImMap σ h)
@[simps] def eigenImIso {φ : F ≅ G} (h : IsEquivariant ρ ρ' φ.hom) :
    eigenIm ρ σ ≅ eigenIm ρ' σ where
  hom := eigenImMap σ h
  inv := eigenImMap σ (isEquivariant_inv h)
  hom_inv_id := by rw [← cancel_epi (eigenImπ _ _)]; simp
  inv_hom_id := by rw [← cancel_epi (eigenImπ _ _)]; simp
variable (ρ)
def eigenImConjIso {c : O →+* O} (hc : Function.Involutive c) :
    eigenIm (ρ.comp c) σ ≅ eigenIm ρ (σ.comp c) where
  hom := eigenImDesc (eigenImπ _ _) fun a => by
    have := act_eigenImπ ρ (σ.comp c) (c a)
    rwa [RingHom.comp_apply, hc] at this
  inv := eigenImDesc (eigenImπ _ _) fun a => by
    have := act_eigenImπ (ρ.comp c) σ (c a)
    rwa [act, RingHom.comp_apply, hc] at this
  hom_inv_id := by rw [← cancel_epi (eigenImπ _ _)]; simp
  inv_hom_id := by rw [← cancel_epi (eigenImπ _ _)]; simp
@[reassoc (attr := simp)] theorem eigenImπ_eigenImConjIso_hom {c : O →+* O}
    (hc : Function.Involutive c) : eigenImπ _ _ ≫ (eigenImConjIso ρ σ hc).hom = eigenImπ _ _ := by
  simp only [eigenImConjIso, eigenImπ_desc]
theorem toBidual_dualMap_eigenImage_inclusion : (cartierDualToBidual _ ≫ dualMap (eigenImι ρ σ)) ≫
    dualMap (eigenImπ ρ σ) = eigenι (dualAct ρ) σ := by
  rw [Category.assoc, ← dualMap_comp, eigenImπ_ι, eigenEval, dualMap_comp,
    ← toBidual_naturality_dualSheafTranspose_assoc, toBidual_dual_comp_dualMap, Category.comp_id]
def dualImIso : dual (eigenIm ρ σ) ≅ eigen (dualAct ρ) σ where
  hom := eigenLift (dualMap (eigenImπ ρ σ)) fun a => by
    rw [act_dualAct, ← dualMap_comp, act_eigenImπ, dualMap_smul]
  inv := cartierDualToBidual _ ≫ dualMap (eigenImι ρ σ)
  hom_inv_id := by
    rw [← cancel_mono (dualMap (eigenImπ ρ σ)), Category.assoc, toBidual_dualMap_eigenImage_inclusion,
      eigenLift_ι, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (eigenι _ _), Category.assoc, eigenLift_ι, toBidual_dualMap_eigenImage_inclusion,
      Category.id_comp]
@[reassoc (attr := simp)] theorem dualImIso_hom_ι :
    (dualImIso ρ σ).hom ≫ eigenι _ _ = dualMap (eigenImπ ρ σ) := rfl
variable {ρ σ}
theorem isIso_eigenπ_of_actsThrough (h : ActsThrough ρ σ) : IsIso (eigenπ ρ σ) :=
  ⟨eigenDesc (𝟙 F) fun a => by rw [Category.comp_id, h a, smulHom_eq_smul_id],
    eigenπ_desc _ _ _ _, by rw [← cancel_epi (eigenπ ρ σ)]; simp⟩
end Im
section Proj
variable (ρ : O →+* End F) (σ : O →+* Γ(X, ⊤))
structure IsEigenProj (ε : F ⟶ F) (D : Γ(X, ⊤)) : Prop where

  act_comp : ∀ a, act ρ a ≫ ε = σ a • ε

  exists_sum : ∃ (n : ℕ) (c : Fin n → Γ(X, ⊤)) (b : Fin n → O),
    ε = ∑ i, c i • act ρ (b i) ∧ D = ∑ i, c i * σ (b i)
variable {ρ σ}
namespace IsEigenProj
variable {ε : F ⟶ F} {D : Γ(X, ⊤)} (h : IsEigenProj ρ σ ε D)
include h
theorem comp_eq_smul {φ : F ⟶ G} (hφ : ∀ a, act ρ a ≫ φ = σ a • φ) : ε ≫ φ = D • φ := by
  obtain ⟨n, c, b, rfl, rfl⟩ := h.exists_sum
  simp only [Preadditive.sum_comp, Linear.smul_comp, hφ, Finset.sum_smul, mul_smul]
theorem isEquivariant : IsEquivariant ρ ρ ε := fun a => by
  obtain ⟨n, c, b, rfl, -⟩ := h.exists_sum
  have e (x : O) : act ρ a ≫ act ρ x = act ρ x ≫ act ρ a :=
    (map_mul ρ x a).symm.trans ((congrArg ρ (mul_comm x a)).trans (map_mul ρ a x))
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp, e]
theorem comp_act (a : O) : ε ≫ act ρ a = σ a • ε := (h.isEquivariant a).symm.trans (h.act_comp a)
theorem pullback (f : Y ⟶ X) : IsEigenProj (pullAct ρ f) (f.appTop.hom.comp σ)
    ((Scheme.Modules.pullback f).map ε) (f.appTop D) where
  act_comp a := by rw [act_pullAct, ← Functor.map_comp, h.act_comp, pullback_map_smul]; rfl
  exists_sum := by
    obtain ⟨n, c, b, rfl, rfl⟩ := h.exists_sum
    refine ⟨n, fun i => f.appTop (c i), b, ?_, by simp⟩
    rw [Functor.map_sum]
    exact Finset.sum_congr rfl fun i _ => pullback_map_smul _ _ _
theorem of_iso {ρ' : O →+* End G} {φ : F ≅ G} (hφ : IsEquivariant ρ ρ' φ.hom) :
    IsEigenProj ρ' σ (φ.inv ≫ ε ≫ φ.hom) D where
  act_comp a := by
    rw [reassoc_of% isEquivariant_inv hφ a, reassoc_of% h.act_comp a, Linear.smul_comp,
      Linear.comp_smul]
  exists_sum := by
    obtain ⟨n, c, b, rfl, e⟩ := h.exists_sum
    refine ⟨n, c, b, ?_, e⟩
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
      hφ _, Iso.inv_hom_id_assoc]
theorem comp_eigenImπ_eq_zero (hD : IsRegularFn D) {k : G ⟶ F} (hk : k ≫ ε = 0) :
    k ≫ eigenImπ ρ σ = 0 :=
  hD.hom_eq_zero (by
    rw [← Linear.comp_smul, ← h.comp_eq_smul (act_eigenImπ ρ σ), reassoc_of% hk, zero_comp])
variable [Mono (cartierDualToBidual F)]
def imToSub : eigenIm ρ σ ⟶ eigen ρ σ :=
  eigenLift (eigenImDesc ε h.act_comp) fun a => by
    rw [← cancel_epi (eigenImπ ρ σ), eigenImπ_desc_assoc, Linear.comp_smul, eigenImπ_desc,
      h.comp_act]
@[reassoc (attr := simp)] theorem eigenImπ_imToSub_ι :
    eigenImπ ρ σ ≫ h.imToSub ≫ eigenι ρ σ = ε := eigenImπ_desc _ h.act_comp
theorem imToSub_ι_eigenImπ : h.imToSub ≫ eigenι ρ σ ≫ eigenImπ ρ σ = D • 𝟙 _ := by
  rw [← cancel_epi (eigenImπ ρ σ), eigenImπ_imToSub_ι_assoc, h.comp_eq_smul (act_eigenImπ ρ σ),
    Linear.comp_smul, Category.comp_id]
variable (hD : IsRegularFn D)
include hD
theorem mono_imToSub : Mono h.imToSub :=
  Preadditive.mono_of_cancel_zero _ fun g hg => hD.hom_eq_zero (by
    rw [← Category.comp_id g, ← Linear.comp_smul, ← h.imToSub_ι_eigenImπ, reassoc_of% hg, zero_comp])
def imIsoImage : eigenIm ρ σ ≅ image ε :=
  have := h.mono_imToSub hD
  have := strongEpi_of_epi (eigenImπ ρ σ)
  image.isoStrongEpiMono (eigenImπ ρ σ) (h.imToSub ≫ eigenι ρ σ) h.eigenImπ_imToSub_ι
@[reassoc (attr := simp)] theorem imIsoImage_hom_ι :
    (h.imIsoImage hD).hom ≫ image.ι ε = h.imToSub ≫ eigenι ρ σ :=
  have := h.mono_imToSub hD
  have := strongEpi_of_epi (eigenImπ ρ σ)
  image.isoStrongEpiMono_hom_comp_ι _ _ h.eigenImπ_imToSub_ι
omit hD
variable (f : Y ⟶ X) (hf : IsRegularFn (f.appTop D))
def pullbackImHom : (Scheme.Modules.pullback f).obj (eigenIm ρ σ) ⟶
    eigenIm (pullAct ρ f) (f.appTop.hom.comp σ) :=
  Abelian.epiDesc ((Scheme.Modules.pullback f).map (eigenImπ ρ σ)) (eigenImπ _ _)
    ((h.pullback f).comp_eigenImπ_eq_zero hf (by
      rw [← h.eigenImπ_imToSub_ι, Functor.map_comp, kernel.condition_assoc, zero_comp]))
@[reassoc (attr := simp)] theorem map_eigenImπ_pullbackImHom :
    (Scheme.Modules.pullback f).map (eigenImπ ρ σ) ≫ h.pullbackImHom f hf = eigenImπ _ _ :=
  Abelian.comp_epiDesc _ _ _
instance epi_pullbackImHom : Epi (h.pullbackImHom f hf) :=
  epi_of_epi_fac (h.map_eigenImπ_pullbackImHom f hf)
variable [Mono (cartierDualToBidual ((Scheme.Modules.pullback f).obj F))]
end IsEigenProj
end Proj
section Examples₂
open Polynomial
variable (F G)
def twoAct : ℤ[X] →+* End (F ⊞ G) :=
  eval₂RingHom' (Int.castRingHom _) (2 • (biprod.snd ≫ biprod.inr : F ⊞ G ⟶ F ⊞ G))
    fun n => Int.cast_commute n _
variable (X) in

def zeroChar : ℤ[X] →+* Γ(X, ⊤) := (Int.castRingHom _).comp constantCoeff
theorem act_twoAct_X : act (twoAct F G) Polynomial.X = 2 • (biprod.snd ≫ biprod.inr) :=
  eval₂_X (S := End (F ⊞ G)) _ _
variable {F G} in

theorem act_comp_of_X {ρ : ℤ[X] →+* End F} {φ : F ⟶ G} (h : act ρ Polynomial.X ≫ φ = 0)
    (a : ℤ[X]) : act ρ a ≫ φ = zeroChar X a • φ := by
  have e : act ρ a = act ρ a.divX ≫ act ρ Polynomial.X + smulHom F (zeroChar X a) := by
    conv_lhs => rw [← X_mul_divX_add a, act, map_add, map_mul]
    exact congrArg _ congr($(RingHom.ext_int (ρ.comp C) (scalarAct F (Int.castRingHom _)))
      (a.coeff 0))
  rw [e, Preadditive.add_comp, Category.assoc, h, Limits.comp_zero, zero_add, smulHom_comp]
  rfl
theorem isEigenProj_twoAct :
    IsEigenProj (twoAct F G) (zeroChar X) (2 • (biprod.fst ≫ biprod.inl)) 2 where
  act_comp := act_comp_of_X (by simp [act_twoAct_X])
  exists_sum := ⟨2, ![2, -1], ![1, Polynomial.X], by
    have e : act (twoAct F G) 1 = 𝟙 _ := map_one (twoAct F G)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, act_twoAct_X, e,
      two_smul, neg_smul, one_smul, ← biprod.total]
    abel, by simp [zeroChar]⟩
def eigenImTwoIso [Mono (cartierDualToBidual F)] (h : IsRegularFn (2 : Γ(X, ⊤))) :
    eigenIm (twoAct F G) (zeroChar X) ≅ F where
  hom := eigenImDesc biprod.fst (act_comp_of_X (by simp [act_twoAct_X]))
  inv := biprod.inl ≫ eigenImπ _ _
  hom_inv_id := by
    have := (isEigenProj_twoAct F G).comp_eigenImπ_eq_zero h (k := biprod.inr) (by simp)
    rw [← cancel_epi (eigenImπ _ _), eigenImπ_desc_assoc, Category.comp_id]
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp [this]
  inv_hom_id := by simp
theorem actsThrough_pull_twoAct (f : Y ⟶ X) (hY : (2 : Γ(Y, ⊤)) = 0) :
    ActsThrough (pullAct (twoAct F G) f) (f.appTop.hom.comp (zeroChar X)) := fun a => by
  have := act_comp_of_X (ρ := pullAct (twoAct F G) f) (φ := 𝟙 _) (by
    rw [act_pullAct, act_twoAct_X, Functor.map_nsmul, Category.comp_id,
      ← Nat.cast_smul_eq_nsmul Γ(Y, ⊤), Nat.cast_ofNat, hY, zero_smul]) a
  rw [Category.comp_id] at this
  rw [this, smulHom_eq_smul_id]
  simp [zeroChar]
variable {F G} in

theorem not_isIso_quotToIm_twoAct {r s : ℕ} (hF : IsVB F r) (hG : IsVB G (s + 1))
    (h : IsRegularFn (2 : Γ(X, ⊤))) (f : Y ⟶ X) [Nonempty Y] (hY : (2 : Γ(Y, ⊤)) = 0) :
    ¬IsIso (quotToIm (twoAct F G) (zeroChar X)) := fun _ => by
  have := mono_toBidual_of_isVectorBundle hF
  have := isIso_eigenπ_of_actsThrough (actsThrough_pull_twoAct F G f hY)
  have h₁ := ((hF.of_iso (asIso (quotToIm _ _) ≪≫ eigenImTwoIso F G h).symm).pullback f).of_iso
    (asIso (eigenπ _ _) ≪≫ pullbackQuotIso _ _ f).symm
  have := h₁.rank_unique ((hF.biprod hG).pullback f)
  omega
example : let L := structureModule (Spec (.of ℤ))
    IsVB (eigenIm (twoAct L L) (zeroChar _)) 1 ∧ ¬IsIso (quotToIm (twoAct L L) (zeroChar _)) := by
  intro L
  have hL : IsVB L 1 := (isFrame_one ⊤).isVB
  have := mono_toBidual_of_isVectorBundle hL
  have h : IsRegularFn (2 : Γ(Spec (.of ℤ), ⊤)) := isRegularFn_of_ne_zero fun e => by
    have := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom e
    rw [map_ofNat, map_zero] at this
    exact absurd (show (2 : ℤ) = 0 from this) (by decide)
  refine ⟨hL.of_iso (eigenImTwoIso L L h).symm, not_isIso_quotToIm_twoAct hL hL h
    (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) ?_⟩
  exact (map_ofNat (Scheme.ΓSpecIso (.of (ZMod 2))).inv.hom 2).symm.trans (map_zero _)
end Examples₂
end GlobalTheory.LieVB


