-- Prove2me | Definitions.hex_01.hex_9b.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_Cohomology
-- name    : GroundTheory_ProfiniteCohomology_MackeyFormula_Cohomology
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T09:38:28.224333+00:00
-- url     : https://prove2.me/theorems/019ba4c9-77fc-5a97-84a3-6858b69f2854
-- title:
--   Cohomology
-- statement:
--   Definitions and structural lemmas for Cohomology, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/Cohomology.lean

import Mathlib
import Definitions.hex_f3.hex_c9.Def_GroundTheory_ProfiniteCohomology_MackeyFormula
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_fc.hex_92.Thm_GroundTheory_ProfCoh_coe_mackeyOpenSubgroup
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_03.hex_97.Thm_GroundTheory_ProfCoh_continuous_mackeyConj
import Theorems.hex_92.hex_30.Thm_GroundTheory_ProfCoh_finite_mackeyDoubleCoset
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_47.hex_2c.Thm_GroundTheory_ProfCoh_isDiscreteRep_mackeyRep
import Theorems.hex_a2.hex_ba.Thm_GroundTheory_ProfCoh_mackeyProj_hom_apply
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
attribute [local simp] GroundTheory.ProfCoh.coe_mackeyOpenSubgroup
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mackeyProj_hom_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
section Additive
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {A B : Rep.{u} k Γ} [IsDiscreteRep A] [IsDiscreteRep B]
theorem cochainsMap_add_alt (f g : A ⟶ B) :
    cochainsMap (f + g) = cochainsMap f + cochainsMap g := by
  ext n c : 3
  apply Subtype.ext
  funext x
  rfl
noncomputable def cohomologyMapAddHom (n : ℕ) :
    (A ⟶ B) →+ (cohomology A n ⟶ cohomology B n) where
  toFun f := cohomologyMap f n
  map_zero' := cohomologyMap_zero n
  map_add' f g := by
    rw [cohomologyMap, cochainsMap_add_alt]
    exact HomologicalComplex.homologyMap_add _ _ _
theorem cohomologyMap_sum_alt {J : Type*} (s : Finset J) (f : J → (A ⟶ B)) (n : ℕ) :
    cohomologyMap (∑ j ∈ s, f j) n = ∑ j ∈ s, cohomologyMap (f j) n :=
  map_sum (cohomologyMapAddHom n) f s
end Additive
section Conj
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  (V : OpenSubgroup G) (ι : H →ₜ* G)
def mackeyConjₜ (x : G) : mackeySubgroup (V : Subgroup G) ι.toMonoidHom x →ₜ* (V : Subgroup G) :=
  ⟨mackeyConj (V : Subgroup G) ι.toMonoidHom x,
    continuous_mackeyConj V (continuous_toMonoidHom ι) x⟩
@[simp]
theorem mackeyConjₜ_toMonoidHom (x : G) :
    (mackeyConjₜ V ι x).toMonoidHom = mackeyConj (V : Subgroup G) ι.toMonoidHom x :=
  rfl
end Conj
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  (V : OpenSubgroup G) (ι : H →ₜ* G) (N : Rep.{u} k (V : Subgroup G)) [IsDiscreteRep N]
instance isDiscreteRep_res_coind :
    IsDiscreteRep (Rep.res ι.toMonoidHom (Rep.coind (V : Subgroup G).subtype N)) :=
  IsDiscreteRep.res (continuous_toMonoidHom ι) _
instance isDiscreteRep_mackeyRep_continuousMonoidHom (x : G) :
    IsDiscreteRep (mackeyRep (V : Subgroup G) ι.toMonoidHom N x) :=
  isDiscreteRep_mackeyRep V (continuous_toMonoidHom ι) N x
instance isDiscreteRep_mackeySummand (x : G) :
    IsDiscreteRep (mackeySummand (V : Subgroup G) ι.toMonoidHom N x) :=
  @isDiscreteRep_coind k H _ _ _ _ (mackeyOpenSubgroup V (continuous_toMonoidHom ι) x)
    (mackeyRep (V : Subgroup G) ι.toMonoidHom N x)
    (isDiscreteRep_mackeyRep_continuousMonoidHom V ι N x) _
noncomputable instance fintype_mackeyDoubleCoset :
    Fintype (MackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom) :=
  have := finite_mackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom
  Fintype.ofFinite _
noncomputable def mackeyCohomologyMap (x : G) (n : ℕ) :
    cohomology (Rep.res ι.toMonoidHom (Rep.coind (V : Subgroup G).subtype N)) n ⟶
      cohomology (mackeyRep (V : Subgroup G) ι.toMonoidHom N x) n :=
  cohomologyMap (mackeyProj (V : Subgroup G) ι.toMonoidHom N x) n ≫
    cohomologyMapAlong (mackeySubgroup (V : Subgroup G) ι.toMonoidHom x).subtype
      (continuous_subgroup_subtype _)
      (coindEvalOne (mackeySubgroup (V : Subgroup G) ι.toMonoidHom x)
        (mackeyRep (V : Subgroup G) ι.toMonoidHom N x)) n
omit [CompactSpace G] in
theorem isIso_shapiroMap_mackey (x : G) (n : ℕ) :
    IsIso (@shapiroMap k H _ _ _ _ _ (mackeyOpenSubgroup V (continuous_toMonoidHom ι) x)
      (mackeyRep (V : Subgroup G) ι.toMonoidHom N x)
      (isDiscreteRep_mackeyRep_continuousMonoidHom V ι N x) n) :=
  @isIso_shapiroMap' k H _ _ _ _ _ (mackeyOpenSubgroup V (continuous_toMonoidHom ι) x)
      (mackeyRep (V : Subgroup G) ι.toMonoidHom N x)
      (isDiscreteRep_mackeyRep_continuousMonoidHom V ι N x) n
theorem mackeyCohomology_bijective (n : ℕ) :
    Function.Bijective fun (c : cohomology (Rep.res ι.toMonoidHom
        (Rep.coind (V : Subgroup G).subtype N)) n)
        (d : MackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom) =>
      (mackeyCohomologyMap V ι N d.out n).hom c := by
  classical
  set P := fun d : MackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom =>
    cohomologyMap (mackeyProj (V : Subgroup G) ι.toMonoidHom N d.out) n
  set I := fun d : MackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom =>
    cohomologyMap (mackeyIncl (V : Subgroup G) ι.toMonoidHom N d) n
  have hIP : ∀ d, I d ≫ P d = 𝟙 _ := fun d => by
    simp only [I, P]
    rw [← cohomologyMap_comp, mackeyIncl_comp_mackeyProj, cohomologyMap_id]
  have hIP' : ∀ d d', d ≠ d' → I d ≫ P d' = 0 := fun d d' h => by
    simp only [I, P]
    rw [← cohomologyMap_comp, mackeyIncl_comp_mackeyProj_of_ne _ _ _ h, cohomologyMap_zero]
  have hsum : ∑ d, P d ≫ I d = 𝟙 _ := by
    simp only [I, P]
    simp_rw [← cohomologyMap_comp]
    rw [← cohomologyMap_sum_alt, sum_mackeyProj_comp_mackeyIncl, cohomologyMap_id]
  set S := fun d : MackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom =>
    @shapiroMap k H _ _ _ _ _ (mackeyOpenSubgroup V (continuous_toMonoidHom ι) d.out)
      (mackeyRep (V : Subgroup G) ι.toMonoidHom N d.out)
      (isDiscreteRep_mackeyRep_continuousMonoidHom V ι N d.out) n
  have key : ∀ d c, (mackeyCohomologyMap V ι N d.out n).hom c = (S d).hom ((P d).hom c) :=
    fun _ _ => rfl
  have hS : ∀ d, Function.Bijective (S d).hom := fun d => by
    have := isIso_shapiroMap_mackey V ι N d.out n
    exact ConcreteCategory.bijective_of_isIso _
  constructor
  · intro c c' hcc
    have hP : ∀ d, (P d).hom c = (P d).hom c' := fun d => by
      have h1 := congrFun hcc d
      simp only [key] at h1
      exact (hS d).1 h1
    have e : ∀ c₀, c₀ = ∑ d, (I d).hom ((P d).hom c₀) := fun c₀ => by
      have := congrArg (fun φ => φ.hom c₀) hsum
      rw [ModuleCat.hom_sum, LinearMap.sum_apply] at this
      exact this.symm
    rw [e c, e c']
    simp only [hP]
  · intro y
    choose z hz using fun d => (hS d).2 (y d)
    refine ⟨∑ d, (I d).hom (z d), funext fun d' => ?_⟩
    change (mackeyCohomologyMap V ι N d'.out n).hom (∑ d, (I d).hom (z d)) = y d'
    rw [key, map_sum, Finset.sum_eq_single d']
    · rw [hom_apply_hom_apply_of_comp_eq (hIP d') (z d')]
      exact hz d'
    · intro d _ hd
      rw [hom_apply_hom_apply_of_comp_eq (hIP' d d' hd) (z d)]
      rfl
    · intro h
      exact absurd (Finset.mem_univ d') h
noncomputable def mackeyCohomologyPi (n : ℕ) :
    cohomology (Rep.res ι.toMonoidHom (Rep.coind (V : Subgroup G).subtype N)) n →ₗ[k]
      ∀ d : MackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom,
        cohomology (mackeyRep (V : Subgroup G) ι.toMonoidHom N d.out) n :=
  LinearMap.pi fun d => (mackeyCohomologyMap V ι N d.out n).hom
theorem mackeyCohomologyPi_apply (n : ℕ)
    (c : cohomology (Rep.res ι.toMonoidHom (Rep.coind (V : Subgroup G).subtype N)) n)
    (d : MackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom) :
    mackeyCohomologyPi V ι N n c d = (mackeyCohomologyMap V ι N d.out n).hom c :=
  rfl
theorem mackeyCohomologyPi_bijective (n : ℕ) : Function.Bijective (mackeyCohomologyPi V ι N n) := by
  have h := mackeyCohomology_bijective V ι N n
  refine ⟨fun c c' hc => h.1 (funext fun d => ?_), fun y => ?_⟩
  · have := congrFun hc d
    rwa [mackeyCohomologyPi_apply, mackeyCohomologyPi_apply] at this
  · obtain ⟨c, hc⟩ := h.2 y
    exact ⟨c, funext fun d => (mackeyCohomologyPi_apply V ι N n c d).trans (congrFun hc d)⟩
noncomputable def mackeyCohomologyEquiv (n : ℕ) :
    cohomology (Rep.res ι.toMonoidHom (Rep.coind (V : Subgroup G).subtype N)) n ≃ₗ[k]
      ∀ d : MackeyDoubleCoset (V : Subgroup G) ι.toMonoidHom,
        cohomology (mackeyRep (V : Subgroup G) ι.toMonoidHom N d.out) n :=
  LinearEquiv.ofBijective (mackeyCohomologyPi V ι N n) (mackeyCohomologyPi_bijective V ι N n)
end GroundTheory.ProfCoh


