-- Prove2me | Definitions.hex_bd.hex_ce.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Descent
-- name    : GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Descent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:23:01.204484+00:00
-- url     : https://prove2.me/theorems/bdce43a4-8c81-530e-a7e5-91ff94cb7ada
-- title:
--   Descent
-- statement:
--   Definitions and structural lemmas for Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/Descent.lean

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_5c.hex_e8.Thm_GroundTheory_ProfCoh_cohomologyInnerConj_eq_id
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp
import Theorems.hex_55.hex_ff.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_congr
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_26.hex_c7.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_eq_cohomologyMap
import Theorems.hex_57.hex_34.Thm_GroundTheory_ProfCoh_cohomologyMap_add
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_04.hex_02.Thm_GroundTheory_ProfCoh_cohomologyMap_comp_cohomologyRes
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply
import Theorems.hex_a1.hex_bb.Thm_GroundTheory_ProfCoh_cohomologyRes_apply_mem_cohomologyConjInvariants
import Theorems.hex_7f.hex_a5.Thm_GroundTheory_ProfCoh_cohomologyRes_comp_cohomologyCores
import Theorems.hex_0a.hex_8e.Thm_GroundTheory_ProfCoh_coindTrace_hom_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
section Nsmul
variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
theorem bijective_nsmul_cohomology (B : Rep.{u} k Γ) [IsDiscreteRep B] (m : ℕ)
    (hB : Function.Bijective fun b : B => m • b) (n : ℕ) :
    Function.Bijective fun x : cohomology B n => m • x := by
  let L : B →ₗ[k] B := m • LinearMap.id
  let e : B ≃ₗ[k] B := LinearEquiv.ofBijective L hB
  have he : ∀ b : B, e b = m • b := fun _ => rfl
  let φ : B ⟶ B := Rep.ofHom ⟨e.symm.toLinearMap, fun g => by
    ext b
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [he, ← map_nsmul, ← he, LinearEquiv.apply_symm_apply]⟩
  have h1 : (m • 𝟙 B) ≫ φ = 𝟙 B := by
    ext b
    change e.symm (m • b) = b
    rw [← he, LinearEquiv.symm_apply_apply]
  have h2 : φ ≫ (m • 𝟙 B) = 𝟙 B := by
    ext b
    change m • e.symm b = b
    rw [← he, LinearEquiv.apply_symm_apply]
  have hf : (fun x : cohomology B n => m • x) = (cohomologyMap (m • 𝟙 B) n).hom := by
    funext x
    rw [cohomologyMap_nsmul_id_apply]
  rw [hf]
  refine Function.bijective_iff_has_inverse.2 ⟨(cohomologyMap φ n).hom, fun x => ?_, fun x => ?_⟩
  · rw [← ModuleCat.comp_apply, ← cohomologyMap_comp, h1, cohomologyMap_id]
    rfl
  · rw [← ModuleCat.comp_apply, ← cohomologyMap_comp, h2, cohomologyMap_id]
    rfl
end Nsmul
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (U : OpenSubgroup G) [(U : Subgroup G).Normal] (A : Rep.{u} k G)
  [IsDiscreteRep A]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
section ResCores
noncomputable def coindTraceTermMor (c : G ⧸ (U : Subgroup G)) :
    Rep.res (U : Subgroup G).subtype
        (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A)) ⟶
      Rep.res (U : Subgroup G).subtype A :=
  Rep.ofHom ⟨coindTraceTerm (U : Subgroup G) A c, fun u => by
    ext f
    induction c using QuotientGroup.induction_on with
    | H x =>
      change coindTraceTerm (U : Subgroup G) A (x : G ⧸ (U : Subgroup G))
          ((Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A)).ρ u f) =
        A.ρ u (coindTraceTerm (U : Subgroup G) A (x : G ⧸ (U : Subgroup G)) f)
      rw [coindTraceTerm_apply, coindTraceTerm_apply]
      change A.ρ x (f.1 (x⁻¹ * u)) = A.ρ u (A.ρ x (f.1 x⁻¹))
      have hv : x⁻¹ * (u : G) * x ∈ (U : Subgroup G) := by
        simpa using ‹(U : Subgroup G).Normal›.conj_mem _ u.2 x⁻¹
      have e : x⁻¹ * (u : G) = (U : Subgroup G).subtype ⟨_, hv⟩ * x⁻¹ := by
        simp only [Subgroup.subtype_apply]
        group
      rw [e, f.2 ⟨_, hv⟩ x⁻¹]
      change A.ρ x (A.ρ (x⁻¹ * u * x) (f.1 x⁻¹)) = A.ρ u (A.ρ x (f.1 x⁻¹))
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 2
      group⟩
omit [IsDiscreteRep A] in

theorem resFunctor_map_coindTrace :
    (Rep.resFunctor (U : Subgroup G).subtype).map (coindTrace (U : Subgroup G) A) =
      ∑ c : G ⧸ (U : Subgroup G), coindTraceTermMor U A c := by
  ext f
  change (coindTrace (U : Subgroup G) A).hom f = (∑ c, coindTraceTermMor U A c).hom f
  rw [coindTrace_hom_apply, Rep.sum_hom, Representation.IntertwiningMap.sum_apply]
  rfl
instance isDiscreteRep_res_coind_res :
    IsDiscreteRep (Rep.res (U : Subgroup G).subtype
      (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A))) :=
  isDiscreteRep_res_subtype _ _
instance isDiscreteRep_resFunctor_obj_coind_res :
    IsDiscreteRep ((Rep.resFunctor (U : Subgroup G).subtype).obj
      (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A))) :=
  isDiscreteRep_res_subtype _ _
theorem cohomologyRes_comp_cohomologyMap_coindTraceTermMor (n : ℕ) (x : G) :
    cohomologyRes (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A))
        (U : Subgroup G) n ≫ cohomologyMap (coindTraceTermMor U A (x : G ⧸ (U : Subgroup G))) n =
      shapiroMap U (Rep.res (U : Subgroup G).subtype A) n ≫ cohomologyConj A (U : Subgroup G) n x := by
  rw [← cohomologyMapAlong_id_eq_cohomologyMap]
  conv_lhs => rw [← Category.id_comp (cohomologyRes _ _ n), ← cohomologyInnerConj_eq_id n
    (Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A)) x]
  rw [cohomologyRes, cohomologyInnerConj, shapiroMap, cohomologyConj, ← cohomologyMapAlong_comp,
    ← cohomologyMapAlong_comp, ← cohomologyMapAlong_comp]
  refine cohomologyMapAlong_congr _ _ _ _ (by ext s; simp) (fun f => ?_) n
  change coindTraceTerm (U : Subgroup G) A (x : G ⧸ (U : Subgroup G))
      ((Rep.coind (U : Subgroup G).subtype (Rep.res (U : Subgroup G).subtype A)).ρ x f) =
    A.ρ x (f.1 1)
  rw [coindTraceTerm_apply]
  change A.ρ x (f.1 (x⁻¹ * x)) = A.ρ x (f.1 1)
  rw [inv_mul_cancel]
theorem cohomologyMap_sum {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {B C : Rep.{u} k Γ} [IsDiscreteRep B] [IsDiscreteRep C] {ι : Type*} (s : Finset ι)
    (f : ι → (B ⟶ C)) (n : ℕ) :
    cohomologyMap (∑ i ∈ s, f i) n = ∑ i ∈ s, cohomologyMap (f i) n := by
  classical
  induction s using Finset.induction with
  | empty => simp [cohomologyMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cohomologyMap_add, ih]
theorem cohomologyCores_comp_cohomologyRes (n : ℕ) :
    cohomologyCores U A n ≫ cohomologyRes A (U : Subgroup G) n =
      ∑ c : G ⧸ (U : Subgroup G), cohomologyConj A (U : Subgroup G) n c.out := by
  rw [cohomologyCores, Category.assoc, cohomologyMap_comp_cohomologyRes, resFunctor_map_coindTrace,
    cohomologyMap_sum, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_lhs => rw [(QuotientGroup.out_eq' c).symm]
  rw [cohomologyRes_comp_cohomologyMap_coindTraceTermMor, IsIso.inv_hom_id_assoc]
theorem cohomologyRes_cohomologyCores_apply (n : ℕ)
    (x : cohomology (Rep.res (U : Subgroup G).subtype A) n) :
    (cohomologyRes A (U : Subgroup G) n).hom ((cohomologyCores U A n).hom x) =
      ∑ c : G ⧸ (U : Subgroup G), (cohomologyConj A (U : Subgroup G) n c.out).hom x := by
  have h := congrArg (fun f => f.hom x) (cohomologyCores_comp_cohomologyRes U A n)
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_sum, LinearMap.comp_apply, LinearMap.sum_apply]
    using h
end ResCores
section Descent
variable (hA : Function.Bijective fun a : A => (U : Subgroup G).index • a)
include hA
omit [(U : Subgroup G).Normal] in

theorem cohomologyRes_injective_of_bijective (n : ℕ) :
    Function.Injective (cohomologyRes A (U : Subgroup G) n).hom := by
  intro x y h
  have hc : ∀ z : cohomology A n, (cohomologyCores U A n).hom ((cohomologyRes A (U : Subgroup G) n).hom z) =
      (U : Subgroup G).index • z := fun z => by
    rw [← ModuleCat.comp_apply, cohomologyRes_comp_cohomologyCores]
    rfl
  apply (bijective_nsmul_cohomology A _ hA n).1
  change (U : Subgroup G).index • x = (U : Subgroup G).index • y
  rw [← hc, ← hc, h]
theorem range_cohomologyRes_of_bijective (n : ℕ) :
    LinearMap.range (cohomologyRes A (U : Subgroup G) n).hom =
      cohomologyConjInvariants A (U : Subgroup G) n := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact cohomologyRes_apply_mem_cohomologyConjInvariants A _ n z
  · intro x hx
    have hAU : Function.Bijective fun a : Rep.res (U : Subgroup G).subtype A =>
        (U : Subgroup G).index • a := hA
    have hbij := bijective_nsmul_cohomology (Rep.res (U : Subgroup G).subtype A) _ hAU n
    obtain ⟨x', hx'⟩ := hbij.2 x
    simp only at hx'
    have hinv : ∀ g : G, (cohomologyConj A (U : Subgroup G) n g).hom x' = x' := fun g => by
      apply hbij.1
      simp only
      rw [← map_nsmul, hx']
      exact hx g
    refine ⟨(cohomologyCores U A n).hom x', ?_⟩
    rw [cohomologyRes_cohomologyCores_apply]
    simp only [hinv, Finset.sum_const, Finset.card_univ]
    rw [← hx', Subgroup.index_eq_card, Nat.card_eq_fintype_card]
noncomputable def coprimeDescentEquiv (n : ℕ) :
    cohomology A n ≃ₗ[k] cohomologyConjInvariants A (U : Subgroup G) n :=
  LinearEquiv.ofBijective
    ((cohomologyRes A (U : Subgroup G) n).hom.codRestrict _
      (cohomologyRes_apply_mem_cohomologyConjInvariants A _ n))
    ⟨fun x y h => cohomologyRes_injective_of_bijective U A hA n (congrArg Subtype.val h),
      fun x => by
        obtain ⟨z, hz⟩ := (range_cohomologyRes_of_bijective U A hA n).ge x.2
        exact ⟨z, Subtype.ext hz⟩⟩
end Descent
end GroundTheory.ProfCoh


