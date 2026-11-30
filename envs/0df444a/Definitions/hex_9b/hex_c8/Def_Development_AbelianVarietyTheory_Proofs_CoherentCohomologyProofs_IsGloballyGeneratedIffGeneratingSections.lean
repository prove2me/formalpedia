-- Prove2me | Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:17:55.571053+00:00
-- url     : https://prove2.me/theorems/9bc8307e-bd15-4d24-b4cf-89177b50278e
-- title:
--   Is Globally Generated Iff Generating Sections
-- statement:
--   Definitions and structural lemmas for Is Globally Generated Iff Generating Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsGloballyGeneratedIffGeneratingSections.lean

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_8f.hex_f7.Thm_GlobalTheory_QCoh_epi_iff_stalkLinear_surjective
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_41.hex_38.Thm_GlobalTheory_QCoh_not_isFiniteQC_tilde_rat
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_bd.hex_54.Thm_GlobalTheory_Twist_stalkEquiv_germ
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_basicOpen_le_nonzeroLocus
import Theorems.hex_9a.hex_60.Thm_GlobalTheory_isGenerated_O1
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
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
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
namespace GlobalTheory
section FiniteSets
variable {X : Scheme.{0}} {L M : LB X}
end FiniteSets
namespace QCoh
variable {X : Scheme.{0}} {F G : X.Modules} {ι : Type}
variable (F) in

def IsGloballyGenerated : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (φ : freeModule X ι ⟶ F), Epi φ
def SpanStalks (s : ι → Γ(F, ⊤)) : Prop :=
  ∀ x : X, Submodule.span (X.presheaf.stalk x)
    (Set.range fun i => (F.presheaf.germ ⊤ x trivial (s i) : (F.presheaf.stalk x :))) = ⊤
def sectionHom (s : Γ(F, ⊤)) : structureModule X ⟶ F :=
  homOfLinear (fun V => LinearMap.toSpanSingleton Γ(X, V) Γ(F, V) (resM F le_top s) ∘ₗ
    (structureModuleSectionsEquiv V).toLinearMap) fun h a =>
      ((resM_smul h (structureModuleSectionsEquiv _ a) (resM F le_top s)).trans
        (congrArg (_ • ·) (resM_resM _ _ _))).symm
theorem sectionHom_app (s : Γ(F, ⊤)) (V : X.Opens) (a : Γ(structureModule X, V)) :
    (sectionHom s).app V a = structureModuleSectionsEquiv V a • resM F le_top s := rfl
def sectionsHom (s : ι → Γ(F, ⊤)) : freeModule X ι ⟶ F :=
  Sigma.desc (f := fun _ : ι => structureModule X) fun i => sectionHom (s i)
variable (X) in

def freeι (i : ι) : structureModule X ⟶ freeModule X ι :=
  Sigma.ι (fun _ : ι => structureModule X) i
variable (X) in

def freeBasis (i : ι) : Γ(freeModule X ι, ⊤) :=
  (freeι X i).app ⊤ ((structureModuleSectionsEquiv ⊤).symm 1)
theorem app_eq_smul (φ : structureModule X ⟶ F) (V : X.Opens) (a : Γ(structureModule X, V)) :
    φ.app V a = structureModuleSectionsEquiv V a •
      resM F le_top (φ.app ⊤ ((structureModuleSectionsEquiv ⊤).symm 1)) := by
  rw [← app_resM, ← Scheme.Modules.Hom.app_smul]
  congr 1
  apply (structureModuleSectionsEquiv V).injective
  rw [map_smul, smul_eq_mul]
  exact ((congrArg (_ * ·) (map_one (resG X le_top))).trans (mul_one _)).symm
@[simp] theorem sectionsHom_app_freeBasis (s : ι → Γ(F, ⊤)) (i : ι) :
    (sectionsHom s).app ⊤ (freeBasis X i) = s i := by
  have e : freeι X i ≫ sectionsHom s = sectionHom (s i) := Sigma.ι_desc _ _
  rw [freeBasis, app_app, e, sectionHom_app, LinearEquiv.apply_symm_apply, one_smul,
    Twist.resM_self]
theorem exists_sum_smul_freeBasis [Fintype ι] (V : X.Opens) (t : Γ(freeModule X ι, V)) :
    ∃ a : ι → Γ(X, V), ∑ i, a i • resM _ le_top (freeBasis X i) = t := by
  classical
  let p : ι → (freeModule X ι ⟶ structureModule X) := fun i =>
    Sigma.desc (f := fun _ : ι => structureModule X) fun j => if j = i then 𝟙 _ else 0
  have hp : ∀ i j, freeι X j ≫ p i = if j = i then 𝟙 _ else 0 := fun i j => Sigma.ι_desc _ _
  have h : ∑ i, p i ≫ freeι X i = 𝟙 _ := by
    refine Sigma.hom_ext (f := fun _ : ι => structureModule X) _ _ fun j => ?_
    change freeι X j ≫ _ = freeι X j ≫ _
    simp [Preadditive.comp_sum, reassoc_of% hp, ite_comp]
  refine ⟨fun i => structureModuleSectionsEquiv V ((p i).app V t), ?_⟩
  conv_rhs => rw [← sum_app_app p (freeι X) h t]
  exact Finset.sum_congr rfl fun i _ => (app_eq_smul _ _ _).symm
theorem range_appLinear_free [Finite ι] (φ : freeModule X ι ⟶ F) (V : X.Opens) :
    LinearMap.range (appLinear φ V) =
      Submodule.span Γ(X, V) (Set.range fun i => resM F le_top (φ.app ⊤ (freeBasis X i))) := by
  have := Fintype.ofFinite ι
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨t, rfl⟩
    obtain ⟨a, rfl⟩ := exists_sum_smul_freeBasis V t
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, appLinear_apply, app_resM]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, app_resM φ le_top _⟩
theorem germ_mem_span (s : ι → Γ(F, ⊤)) {V : X.Opens} {x : X} (hx : x ∈ V) {t : Γ(F, V)}
    (ht : t ∈ Submodule.span Γ(X, V) (Set.range fun i => resM F le_top (s i))) :
    F.presheaf.germ V x hx t ∈ Submodule.span (X.presheaf.stalk x)
      (Set.range fun i => (F.presheaf.germ ⊤ x trivial (s i) : (F.presheaf.stalk x :))) := by
  induction ht using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact Submodule.subset_span ⟨i, (germ_resM le_top hx _).symm⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul a _ _ h => rw [germ_smul]; exact Submodule.smul_mem _ _ h
theorem epi_iff_spanStalks [Finite ι] (φ : freeModule X ι ⟶ F) :
    Epi φ ↔ SpanStalks fun i => φ.app ⊤ (freeBasis X i) := by
  rw [epi_iff_stalkLinear_surjective]
  refine forall_congr' fun x => ?_
  rw [← LinearMap.range_eq_top]
  refine iff_of_eq (congrArg (· = ⊤) (le_antisymm ?_ (Submodule.span_le.2 ?_)))
  · rintro _ ⟨t, rfl⟩
    obtain ⟨V, hx, t, rfl⟩ := (freeModule X ι).presheaf.exists_germ_eq t
    rw [stalkLinear_germ]
    exact germ_mem_span _ hx ((range_appLinear_free φ V).le ⟨t, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, stalkLinear_germ (U := ⊤) φ x trivial _⟩
theorem epi_sectionsHom_iff [Finite ι] (s : ι → Γ(F, ⊤)) : Epi (sectionsHom s) ↔ SpanStalks s := by
  simp only [epi_iff_spanStalks, sectionsHom_app_freeBasis]
theorem SpanStalks.isGloballyGenerated [Finite ι] {s : ι → Γ(F, ⊤)} (h : SpanStalks s) :
    IsGloballyGenerated F :=
  ⟨ι, inferInstance, sectionsHom s, (epi_sectionsHom_iff s).2 h⟩
theorem isGloballyGenerated_iff_spanStalks :
    IsGloballyGenerated F ↔ ∃ (n : ℕ) (s : Fin n → Γ(F, ⊤)), SpanStalks s := by
  refine ⟨fun ⟨ι, _, φ, hφ⟩ => ?_, fun ⟨_, _, h⟩ => h.isGloballyGenerated⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, fun i => φ.app ⊤ (freeBasis X (e.symm i)), fun x => ?_⟩
  rw [← (epi_iff_spanStalks φ).1 hφ x]
  exact congrArg _ (e.symm.surjective.range_comp
    fun i => (F.presheaf.germ ⊤ x trivial (φ.app ⊤ (freeBasis X i)) : (F.presheaf.stalk x :)))
theorem IsGloballyGenerated.of_epi (h : IsGloballyGenerated F) (φ : F ⟶ G) [Epi φ] :
    IsGloballyGenerated G :=
  have ⟨ι, hι, ψ, _⟩ := h
  ⟨ι, hι, ψ ≫ φ, inferInstance⟩
theorem isGloballyGenerated_iff_of_iso (e : F ≅ G) :
    IsGloballyGenerated F ↔ IsGloballyGenerated G :=
  ⟨fun h => h.of_epi e.hom, fun h => h.of_epi e.inv⟩
theorem IsGloballyGenerated.isFiniteQC (h : IsGloballyGenerated F) [F.IsQuasicoherent] :
    IsFiniteQC F :=
  have ⟨_, _, φ, _⟩ := h
  .of_epi φ
end QCoh
open QCoh Twist
section Ample
variable {X : Scheme.{0}} {L M : LB X} {F : X.Modules}
theorem QCoh.IsGloballyGenerated.twist (h : IsGloballyGenerated F) (hM : IsGenerated M) :
    IsGloballyGenerated (twist F M) := by
  obtain ⟨m, b, hb⟩ := isGloballyGenerated_iff_spanStalks.1 h
  have hM' := hM.isLB
  obtain ⟨n, s, hs⟩ := hM
  refine SpanStalks.isGloballyGenerated
    (s := fun p : Fin n × Fin m => (secHom F (s p.1)).app ⊤ (b p.2)) fun x => top_le_iff.1 fun t _ => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ x))
  obtain ⟨V, hV, hx, t, rfl⟩ := exists_germ_eq_of_mem hi t
  obtain ⟨u, rfl⟩ := (bijective_secHom_app hM' (s i) hV).2 t
  rw [← stalkLinear_germ]
  have := Submodule.mem_map_of_mem (f := stalkLinear (secHom F (s i)) x)
    ((hb x).ge (Submodule.mem_top (x := F.presheaf.germ V x hx u)))
  rw [Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨(i, j), (stalkLinear_germ (U := ⊤) _ x trivial _).symm⟩
end Ample
section Converse
variable {X : Scheme.{0}} {L M : LB X} {J : X.Modules}
def Twist.secOfTwist (j : J ⟶ structureModule X) (a : Γ(twist J M, ⊤)) : M.Sec :=
  LB.globalEquiv M ((unitTwistIso M).hom.app ⊤ ((Twist.map M j).app ⊤ a))
theorem Twist.secOfTwist_f (j : J ⟶ structureModule X) (a : Γ(twist J M, ⊤)) (i : M.ι) :
    (secOfTwist j a).f i = resG X (le_inf le_top le_rfl)
      (structureModuleSectionsEquiv _ (j.app _ (coord a i))) := rfl
theorem Twist.exists_mem_nonzeroLocus_secOfTwist (hM : M.IsLB) (j : J ⟶ structureModule X)
    {ι : Type} {a : ι → Γ(twist J M, ⊤)} (ha : SpanStalks a) {U : X.Opens} {x : X} (hx : x ∈ U)
    (t : Γ(J, U)) (ht : structureModuleSectionsEquiv U (j.app U t) = 1) :
    ∃ i, x ∈ nonzeroLocus (secOfTwist j (a i)) := by
  obtain ⟨c, hc⟩ := exists_chart hM x
  let l := (structureModuleStalkEquiv x).toLinearMap ∘ₗ stalkLinear j x ∘ₗ
    (stalkEquiv J hM c hc).toLinearMap
  by_contra! H
  have hle : (⊤ : Submodule (X.presheaf.stalk x) ((twist J M).presheaf.stalk x :)) ≤
      Submodule.comap l (IsLocalRing.maximalIdeal _) := by
    rw [← ha x, Submodule.span_le]
    rintro _ ⟨i, rfl⟩ hu
    refine H i (basicOpen_le_nonzeroLocus _ c ((X.mem_basicOpen _ x hc).2 ?_))
    have hm : x ∈ ⊤ ⊓ M.U c := ⟨trivial, hc⟩
    have e : l ((twist J M).presheaf.germ ⊤ x trivial (a i)) = X.presheaf.germ _ x hm
        (structureModuleSectionsEquiv _ (j.app _ (coord (a i) c))) := by
      rw [← structureModuleStalkEquiv_germ, ← stalkLinear_germ]
      exact congrArg (fun u => structureModuleStalkEquiv x (stalkLinear j x u))
        (stalkEquiv_germ hM c hc (V := ⊤) trivial (a i))
    rw [e] at hu
    rw [secOfTwist_f]
    exact (congrArg IsUnit (X.presheaf.germ_res_apply (homOfLE _) x hc _)).mpr hu
  refine hle (Submodule.mem_top (x := (stalkEquiv J hM c hc).symm (J.presheaf.germ U x hx t))) ?_
  simp only [l, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    stalkLinear_germ, structureModuleStalkEquiv_germ, ht, map_one, isUnit_one]
theorem isGloballyGenerated_toMod_iff (hM : M.IsLB) :
    IsGloballyGenerated (toMod M) ↔ IsGenerated M := by
  rw [← isGloballyGenerated_iff_of_iso (unitTwistIso M)]
  refine ⟨fun h => ?_, fun h => IsGloballyGenerated.twist ?_ h⟩
  · obtain ⟨n, a, ha⟩ := isGloballyGenerated_iff_spanStalks.1 h
    exact ⟨n, fun i => secOfTwist (𝟙 _) (a i), top_le_iff.1 fun x _ => Opens.mem_iSup.2
      (exists_mem_nonzeroLocus_secOfTwist hM (𝟙 _) ha (U := ⊤) trivial
        ((structureModuleSectionsEquiv ⊤).symm 1) rfl)⟩
  · refine SpanStalks.isGloballyGenerated
      (s := fun _ : Unit => (structureModuleSectionsEquiv ⊤).symm 1) fun x => top_le_iff.1 fun t _ => ?_
    obtain ⟨V, hx, t, rfl⟩ := (structureModule X).presheaf.exists_germ_eq t
    rw [← germ_smul_germ_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
def QCoh.toSubscheme (I : X.IdealSheafData) : structureModule X ⟶
    (Scheme.Modules.pushforward I.subschemeι).obj (structureModule I.subscheme) :=
  SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom
def QCoh.idealModule (I : X.IdealSheafData) : X.Modules := kernel (toSubscheme I)
def QCoh.idealModuleι (I : X.IdealSheafData) : idealModule I ⟶ structureModule X :=
  kernel.ι (toSubscheme I)
instance QCoh.mono_idealModuleι (I : X.IdealSheafData) : Mono (idealModuleι I) :=
  inferInstanceAs (Mono (kernel.ι _))
instance QCoh.isQuasicoherent_idealModule (I : X.IdealSheafData) : (idealModule I).IsQuasicoherent :=
  inferInstanceAs (kernel (toSubscheme I)).IsQuasicoherent
instance QCoh.isFiniteQC_idealModule [IsLocallyNoetherian X] (I : X.IdealSheafData) :
    IsFiniteQC (idealModule I) := .of_mono (idealModuleι I)
end Converse
example : IsGloballyGenerated (toMod (ProjSpace.O1 ℚ 2)) :=
  (isGloballyGenerated_toMod_iff (ProjSpace.O1_isLB ℚ 2)).2 (isGenerated_O1 ℚ 2)
example : ¬ IsGloballyGenerated (tilde (R := CommRingCat.of ℤ) (ModuleCat.of ℤ ℚ)) :=
  fun h => not_isFiniteQC_tilde_rat h.isFiniteQC
end GlobalTheory


