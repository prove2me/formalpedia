-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.exists_apply_eq_zero_inner_eq_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:03:26.455482+00:00
-- url     : https://prove2.me/submissions/e8744160-82dd-4257-b61f-54ad394221b0

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Theorems.hex_50.hex_ae.Thm_GroundTheory_Automorphic_AutomorphicForm_inner_aeval_map_rel
import Theorems.hex_53.hex_57.Thm_GroundTheory_Automorphic_PeterssonComplement_aeval_mem
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory Filter Topology CuspidalSpectrum Polynomial UnitaryAdmissible
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {ι : M →ₗ[ℂ] H} {Vc : Submodule ℂ M}
    (hinj : ∀ a ∈ Vc, ι a = 0 → a = 0) {T : Module.End ℂ M} (hTV : ∀ x ∈ Vc, T x ∈ Vc)
    (hT : ∀ x ∈ Vc, ∀ y ∈ Vc, inner ℂ (ι (T x)) (ι y) = inner ℂ (ι x) (ι (T y))) (p : ℝ[X])
    (Z : Submodule ℂ M) (hZV : Z ≤ Vc) [FiniteDimensional ℂ Z] (hZ : ∀ z ∈ Z, T z ∈ Z) {x : M} (hx : x ∈ Z) :
    ∃ m ∈ Z, aeval T (p.map (algebraMap ℝ ℂ)) m = 0 ∧
      ∀ w ∈ Vc, aeval T (p.map (algebraMap ℝ ℂ)) w = 0 →
        inner ℂ (ι x) (ι w) = inner ℂ (ι m) (ι w) := by
  set S := aeval T (p.map (algebraMap ℝ ℂ)) with hS
  have hSym := inner_aeval_map_rel hTV hT p
  have hSZ : ∀ z ∈ Z, S z ∈ Z := PeterssonComplement.aeval_mem hZ _
  set S' : Z →ₗ[ℂ] Z := S.restrict hSZ with hS'
  have hdisj : Disjoint (LinearMap.ker S') (LinearMap.range S') := by
    rw [Submodule.disjoint_def]
    rintro y hyk ⟨z, rfl⟩
    have h1 : S (S z) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hyk)
    have hzV : (z : M) ∈ Vc := hZV z.2
    have hSzV : S z ∈ Vc := hZV (hSZ z z.2)
    have h2 : inner ℂ (ι (S z)) (ι (S z)) = 0 := by
      rw [hSym _ hzV _ hSzV, h1, map_zero, inner_zero_right]
    rw [inner_self_eq_zero] at h2
    exact Subtype.ext (hinj _ hSzV h2)
  have hcompl : IsCompl (LinearMap.ker S') (LinearMap.range S') :=
    (Submodule.isCompl_iff_disjoint _ _ (by
      rw [add_comm, LinearMap.finrank_range_add_finrank_ker])).2 hdisj
  obtain ⟨m, hm, r, ⟨z, rfl⟩, hmr⟩ :=
    Submodule.mem_sup.1 (hcompl.sup_eq_top ▸ Submodule.mem_top : (⟨x, hx⟩ : Z) ∈ _)
  refine ⟨m, m.2, congrArg Subtype.val (LinearMap.mem_ker.1 hm), fun w hw hwk => ?_⟩
  have hxe : x = (m : M) + S z := congrArg Subtype.val hmr.symm
  rw [hxe, map_add, inner_add_left, hSym _ (hZV z.2) _ hw, hwk, map_zero, inner_zero_right, add_zero]
end GroundTheory.Automorphic.AutomorphicForm
