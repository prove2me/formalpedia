-- Prove2me | Definitions.hex_c7.hex_2e.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_DivisorModule
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_DivisorModule
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:13:08.437414+00:00
-- url     : https://prove2.me/theorems/c72ea1ba-3150-546f-9366-2970c68dc68e
-- title:
--   Divisor Module
-- statement:
--   Definitions and structural lemmas for Divisor Module, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/DivisorModule.lean

import Mathlib
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_4b.hex_d1.Def_GroundTheory_ProfiniteCohomology_GaloisModules_CoeGalRootsOfUnityHomApply
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_bd.hex_f8.Def_GroundTheory_ProfiniteCohomology_TorsionDualDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_59.hex_52.Thm_GroundTheory_ProfCoh_H1Iso_hom
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.H1Iso_hom
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
noncomputable section
section Triv
variable (G : Type) [Group G] (A : Type) [AddCommGroup A]
abbrev trivRep : Rep.{0} (ULift.{0} ℤ) G := Rep.of (intRep.{0} (1 : G →* AddMonoid.End A))
instance isDiscreteRep_trivRep [TopologicalSpace G] [IsTopologicalGroup G] :
    IsDiscreteRep (trivRep G A) :=
  ⟨fun a => by
    have : stabilizer (trivRep G A).ρ a = ⊤ := by
      ext g
      simp only [mem_stabilizer, Subgroup.mem_top, iff_true]
      rfl
    rw [this]
    exact isOpen_univ⟩
end Triv
section DivFun
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {I : Type} {H : I → Type} [∀ i, Group (H i)] (φ : ∀ i, H i →* G) (A : Type) [AddCommGroup A]
def divFun : AddSubgroup (I → G → A) where
  carrier := {f | {i | f i ≠ 0}.Finite ∧
    ∀ i, IsLocallyConstant (f i) ∧ ∀ (h : H i) (x : G), f i (φ i h * x) = f i x}
  add_mem' {f g} hf hg := by
    refine ⟨(hf.1.union hg.1).subset fun i hi => ?_, fun i => ⟨(hf.2 i).1.add (hg.2 i).1, fun h x => ?_⟩⟩
    · by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hi (by rw [Pi.add_apply, hc.1, hc.2, add_zero])
    · simp only [Pi.add_apply, (hf.2 i).2, (hg.2 i).2]
  zero_mem' := ⟨by simp, fun i => ⟨IsLocallyConstant.const 0, fun _ _ => rfl⟩⟩
  neg_mem' {f} hf := by
    refine ⟨hf.1.subset fun i hi => ?_, fun i => ⟨(hf.2 i).1.neg, fun h x => ?_⟩⟩
    · simp only [Set.mem_ofPred_eq, Pi.neg_apply, ne_eq, neg_eq_zero] at hi ⊢
      exact hi
    · simp only [Pi.neg_apply, (hf.2 i).2]
def divFunAction : G →* AddMonoid.End (divFun φ A) where
  toFun g :=
    { toFun := fun f => ⟨fun i x => (f : I → G → A) i (x * g), by
        refine ⟨f.2.1.subset fun i hi => ?_, fun i => ⟨(f.2.2 i).1.comp_continuous
          (continuous_mul_const g), fun h x => ?_⟩⟩
        · intro hc
          apply hi
          show (fun x => (f : I → G → A) i (x * g)) = 0
          funext x
          rw [hc]
          rfl
        · simp only [mul_assoc, (f.2.2 i).2]⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_one' := by
    ext f i x
    simp only [mul_one]
    rfl
  map_mul' g₁ g₂ := by
    ext f i x
    show (f : I → G → A) i (x * (g₁ * g₂)) = (f : I → G → A) i (x * g₁ * g₂)
    rw [mul_assoc]
omit [IsTopologicalGroup G] in

theorem exists_mem_nhds_one_forall_mul_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {X : Type*} {f : G → X} (hf : IsLocallyConstant f) :
    ∃ V ∈ nhds (1 : G), ∀ x : G, ∀ v ∈ V, f (x * v) = f x := by
  have hN : ∀ x : G, {w | f (x * w) = f x} ∈ nhds (1 : G) := fun x =>
    ((hf.isOpen_fiber (f x)).preimage (continuous_const_mul x)).mem_nhds (by simp)
  choose W hWo hW1 hWW using fun x => exists_open_nhds_one_split (hN x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (fun y => x⁻¹ * y) ⁻¹' W x)
    (fun x => (hWo x).preimage (continuous_const_mul x⁻¹))
    (fun y _ => Set.mem_iUnion.2 ⟨y, by simpa using hW1 y⟩)
  refine ⟨⋂ x ∈ t, W x, (Filter.biInter_finset_mem t).2 fun x _ => (hWo x).mem_nhds (hW1 x), ?_⟩
  intro y v hv
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  have hv' : v ∈ W x := Set.mem_iInter₂.1 hv x hxt
  have h1 : f (x * (x⁻¹ * y * v)) = f x := hWW x _ hyx _ hv'
  have h2 : f (x * (x⁻¹ * y * 1)) = f x := hWW x _ hyx _ (hW1 x)
  rw [mul_one, mul_inv_cancel_left] at h2
  rw [mul_assoc x⁻¹, mul_inv_cancel_left] at h1
  rw [h1, h2]
abbrev divFunRep : Rep.{0} (ULift.{0} ℤ) G := Rep.of (intRep.{0} (divFunAction φ A))
instance isDiscreteRep_divFunRep [CompactSpace G] : IsDiscreteRep (divFunRep φ A) := by
  refine ⟨fun f => ?_⟩
  have hfin := f.2.1
  choose V hV hVf using fun i => exists_mem_nhds_one_forall_mul_eq ((f.2.2 i).1)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  refine Filter.mem_of_superset ((Filter.biInter_mem hfin).2 fun i _ => hV i) ?_
  intro g hg
  rw [SetLike.mem_coe, mem_stabilizer]
  apply Subtype.ext
  funext i x
  show (f : I → G → A) i (x * g) = (f : I → G → A) i x
  by_cases hi : i ∈ {i | (f : I → G → A) i ≠ 0}
  · exact hVf i x g (Set.mem_iInter₂.1 hg i hi)
  · simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hi
    rw [hi]
    rfl
def divFunEval (i : I) : Rep.res (φ i) (divFunRep φ A) ⟶ trivRep (H i) A :=
  Rep.ofHom ⟨uliftIntLinearMap
    { toFun := fun f : divFun φ A => (f : I → G → A) i 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl },
    fun h => LinearMap.ext fun f => by
      show (f : I → G → A) i (1 * φ i h) = (f : I → G → A) i 1
      rw [one_mul, ← mul_one (φ i h), (f.2.2 i).2]⟩
def divFunMap {B : Type} [AddCommGroup B] (g : A →+ B) : divFunRep φ A ⟶ divFunRep φ B :=
  Rep.ofHom ⟨uliftIntLinearMap
    { toFun := fun f : divFun φ A => ⟨fun i x => g ((f : I → G → A) i x), by
        refine ⟨f.2.1.subset fun i hi => ?_, fun i => ⟨(f.2.2 i).1.comp g, fun h x => ?_⟩⟩
        · intro hc
          apply hi
          show (fun x => g ((f : I → G → A) i x)) = 0
          funext x
          rw [hc, Pi.zero_apply, Pi.zero_apply, map_zero]
        · show g ((f : I → G → A) i (φ i h * x)) = g ((f : I → G → A) i x)
          rw [(f.2.2 i).2]⟩
      map_zero' := Subtype.ext (funext fun _ => funext fun _ => map_zero g)
      map_add' := fun f₁ f₂ => Subtype.ext (funext fun _ => funext fun _ => map_add g _ _) },
    fun _ => LinearMap.ext fun _ => rfl⟩
abbrev ratToQZ : ℚ →+ QZ := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
theorem ratToQZ_eq_zero_iff (q : ℚ) : ratToQZ q = 0 ↔ ∃ n : ℤ, (n : ℚ) = q := by
  have : ratToQZ q = 0 ↔ q ∈ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.eq_zero_iff q
  rw [this, AddSubgroup.mem_zmultiples_iff]
  simp
def divFunSequence : ShortComplex (Rep.{0} (ULift.{0} ℤ) G) :=
  ShortComplex.mk (divFunMap φ ℤ (Int.castAddHom ℚ)) (divFunMap φ ℚ ratToQZ) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext i x
    exact (ratToQZ_eq_zero_iff _).2 ⟨((f : divFun φ ℤ) : I → G → ℤ) i x, rfl⟩)
instance isDiscreteRep_divFunSequence_X₁ [CompactSpace G] : IsDiscreteRep (divFunSequence φ).X₁ :=
  inferInstanceAs (IsDiscreteRep (divFunRep φ ℤ))
instance isDiscreteRep_divFunSequence_X₂ [CompactSpace G] : IsDiscreteRep (divFunSequence φ).X₂ :=
  inferInstanceAs (IsDiscreteRep (divFunRep φ ℚ))
instance isDiscreteRep_divFunSequence_X₃ [CompactSpace G] : IsDiscreteRep (divFunSequence φ).X₃ :=
  inferInstanceAs (IsDiscreteRep (divFunRep φ QZ))
end DivFun
section Cohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {I : Type} {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, CompactSpace (H i)] [∀ i, TotallyDisconnectedSpace (H i)]
  (φ : ∀ i, H i →* G) (hφ : ∀ i, Continuous (φ i))
section TrivSeq
variable (Γ : Type) [Group Γ]
omit [CompactSpace G] [TotallyDisconnectedSpace G] in

def trivMap {A B : Type} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) :
    trivRep Γ A ⟶ trivRep Γ B :=
  Rep.ofHom ⟨uliftIntLinearMap g, fun _ => LinearMap.ext fun _ => rfl⟩
def trivSequence : ShortComplex (Rep.{0} (ULift.{0} ℤ) Γ) :=
  ShortComplex.mk (trivMap Γ (Int.castAddHom ℚ)) (trivMap Γ ratToQZ) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro n
    exact (ratToQZ_eq_zero_iff _).2 ⟨(n : ℤ), rfl⟩)
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]
instance isDiscreteRep_trivSequence_X₁ : IsDiscreteRep (trivSequence Γ).X₁ :=
  inferInstanceAs (IsDiscreteRep (trivRep Γ ℤ))
instance isDiscreteRep_trivSequence_X₂ : IsDiscreteRep (trivSequence Γ).X₂ :=
  inferInstanceAs (IsDiscreteRep (trivRep Γ ℚ))
instance isDiscreteRep_trivSequence_X₃ : IsDiscreteRep (trivSequence Γ).X₃ :=
  inferInstanceAs (IsDiscreteRep (trivRep Γ QZ))
end TrivSeq
def divFunEvalSequence (i : I) :
    (divFunSequence φ).map (Rep.resFunctor (φ i)) ⟶ trivSequence (H i) where
  τ₁ := divFunEval φ ℤ i
  τ₂ := divFunEval φ ℚ i
  τ₃ := divFunEval φ QZ i
  comm₁₂ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    rfl
  comm₂₃ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    rfl
end Cohomology
end
end GroundTheory.ProfCoh


