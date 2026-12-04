-- Prove2me | Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T06:31:59.374769+00:00
-- url     : https://prove2.me/theorems/3c3eb38c-c957-5be5-af47-27c3cf951d88
-- title:
--   Is Frame Of Forall Exists
-- statement:
--   Definitions and structural lemmas for Is Frame Of Forall Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFrameOfForallExists.lean

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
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
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_QCoh_isBaseChange_pullbackSections
import Theorems.hex_1d.hex_ad.Thm_GlobalTheory_QCoh_mono_of_locally_app_injective
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_QCoh_pullbackSections_res
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl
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
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {ι : Type} [Fintype ι]
def IsFrame (e : ι → Γ(F, U)) : Prop :=
  ∀ (V : X.Opens) (h : V ≤ U),
    Function.Bijective (Fintype.linearCombination Γ(X, V) fun i => resM F h (e i))
theorem resM_linearCombination (e : ι → Γ(F, U)) (h : V ≤ U) (h' : W ≤ V) (a : ι → Γ(X, V)) :
    resM F h' (Fintype.linearCombination Γ(X, V) (fun i => resM F h (e i)) a) =
      Fintype.linearCombination Γ(X, W) (fun i => resM F (h'.trans h) (e i))
        fun i => resG X h' (a i) := by
  simp only [Fintype.linearCombination_apply, map_sum, resM_smul, resM_resM]
namespace IsFrame
variable {e : ι → Γ(F, U)}
def basis (he : IsFrame e) (h : V ≤ U) : Module.Basis ι Γ(X, V) Γ(F, V) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ (he V h)).symm
theorem basis_equivFun_symm (he : IsFrame e) (h : V ≤ U) (a : ι → Γ(X, V)) :
    (he.basis h).equivFun.symm a = ∑ i, a i • resM F h (e i) := by
  rw [basis, Module.Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    Fintype.linearCombination_apply]
@[simp] theorem basis_apply (he : IsFrame e) (h : V ≤ U) (i : ι) :
    he.basis h i = resM F h (e i) := by
  classical
  have := he.basis_equivFun_symm h (Pi.single i 1)
  rw [Module.Basis.equivFun_symm_apply] at this
  simpa [Pi.single_apply] using this
theorem res (he : IsFrame e) (h : V ≤ U) : IsFrame fun i => resM F h (e i) := fun W h' => by
  simpa only [resM_resM] using he W (h'.trans h)
end IsFrame
theorem isFrame_of_forall_exists {e : ι → Γ(F, U)}
    (H : ∀ (V : X.Opens) (h : V ≤ U) (x : X), x ∈ V → ∃ (W : X.Opens) (h' : W ≤ V), x ∈ W ∧
      Function.Bijective (Fintype.linearCombination Γ(X, W) fun i => resM F (h'.trans h) (e i))) :
    IsFrame e := by
  have inj (V : X.Opens) (h : V ≤ U) :
      Function.Injective (Fintype.linearCombination Γ(X, V) fun i => resM F h (e i)) := by
    intro a b hab
    choose W hW hx hb using fun x : V => H V h x x.2
    funext i
    refine fun_ext_of_cover W hW (fun x hxV => Opens.mem_iSup.2 ⟨⟨x, hxV⟩, hx _⟩) fun x => ?_
    have := congrArg (resM F (hW x)) hab
    rw [resM_linearCombination, resM_linearCombination] at this
    exact congrFun ((hb x).1 this) i
  refine fun V h => ⟨inj V h, fun s => ?_⟩
  choose W hW hx hb using fun x : V => H V h x x.2
  have hc : V ≤ iSup W := fun x hxV => Opens.mem_iSup.2 ⟨⟨x, hxV⟩, hx _⟩
  choose a ha using fun x => (hb x).2 (resM F (hW x) s)
  have key (x y : V) : (fun i => resG X (inf_le_left : W x ⊓ W y ≤ W x) (a x i)) =
      fun i => resG X (inf_le_right : W x ⊓ W y ≤ W y) (a y i) := by
    apply inj _ (inf_le_left.trans ((hW x).trans h))
    rw [← resM_linearCombination e ((hW x).trans h), ← resM_linearCombination e ((hW y).trans h),
      ha, ha, resM_resM, resM_resM]
  choose b hb' using fun i => exists_fun_of_cover W hW hc (fun x => a x i)
    fun x y => congrFun (key x y) i
  refine ⟨b, sec_ext_of_cover W hW hc fun x => ?_⟩
  rw [resM_linearCombination, ← ha x]
  exact congrArg _ (funext fun i => hb' i x)
namespace IsFrame
variable {e : ι → Γ(F, U)}
theorem bijective_stalk (he : IsFrame e) (x : X) (hx : x ∈ U) :
    Function.Bijective (Fintype.linearCombination (X.presheaf.stalk x)
      fun i => (F.presheaf.germ U x hx (e i) : (F.presheaf.stalk x :))) := by
  have hg (V : X.Opens) (h : V ≤ U) (hxV : x ∈ V) (a : ι → Γ(X, V)) :
      F.presheaf.germ V x hxV (Fintype.linearCombination Γ(X, V) (fun i => resM F h (e i)) a) =
        Fintype.linearCombination (X.presheaf.stalk x)
          (fun i => (F.presheaf.germ U x hx (e i) : (F.presheaf.stalk x :)))
          fun i => X.presheaf.germ V x hxV (a i) := by
    simp only [Fintype.linearCombination_apply, map_sum, QCoh.germ_smul, germ_resM]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    choose W hW b hb using fun i => X.presheaf.exists_germ_eq (a i)
    let V : X.Opens := U ⊓ Finset.univ.inf W
    have hxV : x ∈ V := ⟨hx, by
      rw [Opens.coe_finset_inf]; simpa using hW⟩
    have hV (i : ι) : V ≤ W i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
    have hb' (i : ι) : X.presheaf.germ V x hxV (resG X (hV i) (b i)) = a i := by
      rw [← hb i]; exact X.presheaf.germ_res_apply (homOfLE (hV i)) x hxV (b i)
    have h0 := hg V inf_le_left hxV fun i => resG X (hV i) (b i)
    simp only [hb'] at h0
    rw [show (fun i => a i) = a from rfl, ha, ← map_zero (F.presheaf.germ V x hxV).hom] at h0
    obtain ⟨V', hxV', i₁, i₂, h1⟩ := F.presheaf.germ_eq x hxV hxV _ _ h0
    have h2 : resM F i₁.le (Fintype.linearCombination Γ(X, V) (fun i => resM F inf_le_left (e i))
      fun i => resG X (hV i) (b i)) = 0 := h1.trans (map_zero _)
    rw [resM_linearCombination, ← map_zero (Fintype.linearCombination Γ(X, V')
      fun i => resM F (i₁.le.trans inf_le_left) (e i))] at h2
    funext i
    have h3 := congrFun ((he V' _).1 h2) i
    rw [← hb' i, ← X.presheaf.germ_res_apply i₁ x hxV']
    exact (congrArg _ h3).trans (map_zero _)
  · intro t
    obtain ⟨V, h, hxV, s, rfl⟩ := Twist.exists_germ_eq_of_mem hx t
    obtain ⟨a, rfl⟩ := (he V h).2 s
    exact ⟨_, (hg V h hxV a).symm⟩
def stalkBasis (he : IsFrame e) (x : X) (hx : x ∈ U) :
    Module.Basis ι (X.presheaf.stalk x) (F.presheaf.stalk x :) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ (he.bijective_stalk x hx)).symm
@[simp] theorem stalkBasis_apply (he : IsFrame e) (x : X) (hx : x ∈ U) (i : ι) :
    he.stalkBasis x hx i = F.presheaf.germ U x hx (e i) := by
  classical
  simp [stalkBasis, Fintype.linearCombination_apply, Pi.single_apply]
theorem pullback [F.IsQuasicoherent] (he : IsFrame e) (f : Y ⟶ X) :
    IsFrame fun i => QCoh.pullbackSections f F (le_refl (f ⁻¹ᵁ U)) (e i) := by
  refine isFrame_of_forall_exists fun V h y hy => ?_
  obtain ⟨U', hU', hyU', hle⟩ := QCoh.exists_affine_mem_le (f y) (h hy)
  obtain ⟨W, hW, hyW, hWle⟩ := QCoh.exists_affine_mem_le (U := V ⊓ f ⁻¹ᵁ U') y ⟨hy, hyU'⟩
  refine ⟨W, hWle.trans inf_le_left, hyW, ?_⟩
  have e₁ : W ≤ f ⁻¹ᵁ U' := hWle.trans inf_le_right
  letI := QCoh.appLEAlgebra f e₁
  letI := QCoh.appLEModule f ((Scheme.Modules.pullback f).obj F) e₁
  haveI := QCoh.appLE_isScalarTower f ((Scheme.Modules.pullback f).obj F) e₁
  let b := (QCoh.isBaseChange_pullbackSections f F hW hU' e₁).basis (he.basis hle)
  have hb (i : ι) : b i = resM _ ((hWle.trans inf_le_left).trans h)
      (QCoh.pullbackSections f F (le_refl (f ⁻¹ᵁ U)) (e i)) := by
    rw [IsBaseChange.basis_apply, basis_apply]
    exact (QCoh.pullbackSections_res f F e₁ hle _).trans
      (QCoh.res_pullbackSections f F _ _ _).symm
  have : Fintype.linearCombination Γ(Y, W) (fun i => resM _ ((hWle.trans inf_le_left).trans h)
      (QCoh.pullbackSections f F (le_refl (f ⁻¹ᵁ U)) (e i))) = b.equivFun.symm.toLinearMap := by
    ext a : 1
    simp [Fintype.linearCombination_apply, hb]
  rw [this]
  exact b.equivFun.symm.bijective
variable {e' : ι → Γ(G, U)}
def equiv (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) : Γ(F, V) ≃ₗ[Γ(X, V)] Γ(G, V) :=
  (he.basis h).equiv (he'.basis h) (Equiv.refl ι)
theorem equiv_resM_frame (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) (i : ι) :
    he.equiv he' h (resM F h (e i)) = resM G h (e' i) := by
  rw [← he.basis_apply, equiv, Module.Basis.equiv_apply, basis_apply, Equiv.refl_apply]
theorem equiv_resM (he : IsFrame e) (he' : IsFrame e') (h : V ≤ U) (h' : W ≤ V) (s : Γ(F, V)) :
    he.equiv he' (h'.trans h) (resM F h' s) = resM G h' (he.equiv he' h s) := by
  obtain ⟨a, rfl⟩ := (he V h).2 s
  simp only [Fintype.linearCombination_apply, map_sum, resM_smul, resM_resM, map_smul,
    equiv_resM_frame]
def restrictIso (he : IsFrame e) (he' : IsFrame e') (g : Y ⟶ X) [IsOpenImmersion g]
    (hg : g.opensRange ≤ U) : F.restrict g ≅ G.restrict g :=
  Twist.restrictIsoOfLinear (fun _ h => he.equiv he' h) (fun h h' s => he.equiv_resM he' h h' s)
    g hg
def iso {e : ι → Γ(F, ⊤)} {e' : ι → Γ(G, ⊤)} (he : IsFrame e) (he' : IsFrame e') : F ≅ G :=
  isoOfLinear (fun _ => he.equiv he' le_top) fun h s => he.equiv_resM he' le_top h s
end IsFrame
variable (X) in

def freeFrame (ι : Type) (i : ι) : Γ(freeModule X ι, ⊤) :=
  Scheme.Modules.Hom.app (M := structureModule X) (N := freeModule X ι)
    (SheafOfModules.ιFree i) ⊤ (1 : Γ(X, ⊤))
variable (F) in

def IsVB (r : ℕ) : Prop := ∀ x : X, ∃ (U : X.Opens) (e : Fin r → Γ(F, U)), x ∈ U ∧ IsFrame e
variable {r s : ℕ}
namespace IsVB
end IsVB
variable (F) in

structure Sub where

  sec (V : X.Opens) : Submodule Γ(X, V) Γ(F, V)

  res_mem {V W : X.Opens} (h : W ≤ V) {s : Γ(F, V)} : s ∈ sec V → resM F h s ∈ sec W

  mem_of_local {V : X.Opens} {s : Γ(F, V)} :
    (∀ x ∈ V, ∃ (W : X.Opens) (h : W ≤ V), x ∈ W ∧ resM F h s ∈ sec W) → s ∈ sec V
namespace Sub
variable (N : Sub F)
def res (h : W ≤ V) : N.sec V →+ N.sec W where
  toFun s := ⟨resM F h s.1, N.res_mem h s.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
def presheaf : TopCat.Presheaf Ab.{0} X where
  obj V := AddCommGrpCat.of (N.sec V.unop)
  map f := AddCommGrpCat.ofHom (N.res (leOfHom f.unop))
  map_id V := by
    ext s
    exact resM_self _ _
  map_comp f g := by
    ext s
    exact (resM_resM _ _ _).symm
theorem isSheaf_presheaf : N.presheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ W sf hsf
  obtain ⟨t, ht⟩ := exists_sec_of_cover W (le_iSup W) le_rfl (fun k => (sf k).1)
    fun k l => congrArg Subtype.val (hsf k l)
  refine ⟨⟨t, N.mem_of_local fun x hx => ?_⟩, fun k => Subtype.ext (ht k), fun u hu =>
    Subtype.ext (sec_ext_of_cover W (le_iSup W) le_rfl fun k =>
      (congrArg Subtype.val (hu k)).trans (ht k).symm)⟩
  obtain ⟨k, hk⟩ := Opens.mem_iSup.1 hx
  exact ⟨W k, le_iSup W k, hk, (ht k).symm ▸ (sf k).2⟩
def toMod : X.Modules :=
  letI : ∀ V, Module (X.ringCatSheaf.obj.obj V) (N.presheaf.obj V) :=
    fun V => inferInstanceAs (Module Γ(X, V.unop) (N.sec V.unop))
  { val := PresheafOfModules.ofPresheaf N.presheaf fun _ _ f r m =>
      Subtype.ext (resM_smul (leOfHom f.unop) r m.1)
    isSheaf := N.isSheaf_presheaf }
def incl : N.toMod ⟶ F :=
  homOfLinear (F := N.toMod) (fun V => (N.sec V).subtype) fun _ _ => rfl
def mkSec (s : Γ(F, V)) (hs : s ∈ N.sec V) : Γ(N.toMod, V) := (⟨s, hs⟩ : N.sec V)
@[simp] theorem incl_app_mkSec (s : Γ(F, V)) (hs : s ∈ N.sec V) : N.incl.app V (N.mkSec s hs) = s := rfl
theorem incl_app_injective (V : X.Opens) : Function.Injective (N.incl.app V) := Subtype.val_injective
instance mono_incl : Mono N.incl :=
  QCoh.mono_of_locally_app_injective _ fun W _ hx => ⟨W, hx, le_rfl, N.incl_app_injective W⟩
def lift (φ : G ⟶ F) (h : ∀ V s, φ.app V s ∈ N.sec V) : G ⟶ N.toMod :=
  homOfLinear (G := N.toMod) (fun V => (appLinear φ V).codRestrict (N.sec V) (h V))
    fun hW s => Subtype.ext (app_resM φ hW s)
end Sub
def Sub.ker (φ : F ⟶ G) : Sub F where
  sec V := LinearMap.ker (appLinear φ V)
  res_mem h s hs := (app_resM φ h s).trans ((congrArg _ hs).trans (map_zero _))
  mem_of_local {V s} H := by
    choose W hW hx hs using fun x : V => H x x.2
    exact sec_ext_of_cover W hW (fun x hxV => Opens.mem_iSup.2 ⟨⟨x, hxV⟩, hx _⟩) fun x =>
      (app_resM φ _ s).symm.trans ((hs x).trans (map_zero _).symm)
def Sub.iInf {κ : Type*} (N : κ → Sub F) : Sub F where
  sec V := ⨅ k, (N k).sec V
  res_mem h _ hs := (Submodule.mem_iInf _).2 fun k =>
    (N k).res_mem h ((Submodule.mem_iInf _).1 hs k)
  mem_of_local H := (Submodule.mem_iInf _).2 fun k => (N k).mem_of_local fun x hx =>
    have ⟨W, h, hxW, hs⟩ := H x hx
    ⟨W, h, hxW, (Submodule.mem_iInf _).1 hs k⟩
def Sub.ofStalks (N : ∀ x : X, Submodule (X.presheaf.stalk x) (F.presheaf.stalk x :)) : Sub F where
  sec V :=
    { carrier := {s | ∀ (x : X) (hx : x ∈ V), F.presheaf.germ V x hx s ∈ N x}
      add_mem' := fun hs ht x hx => by rw [map_add]; exact add_mem (hs x hx) (ht x hx)
      zero_mem' := fun x hx => by rw [map_zero]; exact zero_mem _
      smul_mem' := fun a s hs x hx => by
        rw [QCoh.germ_smul]; exact (N x).smul_mem _ (hs x hx) }
  res_mem h s hs x hx := by rw [germ_resM]; exact hs x (h hx)
  mem_of_local H x hx := by
    obtain ⟨W, h, hxW, hs⟩ := H x hx
    have := hs x hxW
    rwa [germ_resM] at this
example (s : Γ(F, V)) :
    (s ∈ (Sub.ker (𝟙 F)).sec V ↔ s = 0) ∧ s ∈ (Sub.ker (0 : F ⟶ G)).sec V :=
  ⟨Iff.rfl, rfl⟩
end GlobalTheory.VB


