-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.sup_orthRel_eq_of_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:30.73761+00:00
-- url     : https://prove2.me/submissions/f9c54430-5caa-41fd-a62c-7c285a7b8c68

import Mathlib
import Definitions.hex_52.hex_e7.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCusp
import Definitions.hex_5f.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_PeterssonComplement
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Theorems.hex_a4.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_sup_orthRel_eq
import Theorems.hex_42.hex_58.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_apply_eq_zero_inner_eq_rel
import Theorems.hex_3d.hex_59.Thm_GroundTheory_Automorphic_PeterssonComplement_apply_aeval_comm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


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
theorem _root_.solution {ι : M →ₗ[ℂ] H} {Vc U : Submodule ℂ M} (hU : U ≤ Vc)
    (hinj : ∀ a ∈ Vc, ι a = 0 → a = 0) {T : Module.End ℂ M} (hTV : ∀ x ∈ Vc, T x ∈ Vc)
    (hT : ∀ x ∈ Vc, ∀ y ∈ Vc, inner ℂ (ι (T x)) (ι y) = inner ℂ (ι x) (ι (T y)))
    (hUT : ∀ u ∈ U, T u ∈ U)
    (h : ∀ v ∈ Vc, ∃ V₀ : Submodule ℂ M, V₀ ≤ Vc ∧ v ∈ V₀ ∧ (∀ z ∈ V₀, T z ∈ V₀) ∧
      (∀ x ∈ V₀, ∃ p : ℝ[X], aeval T (p.map (algebraMap ℝ ℂ)) x = 0 ∧
        FiniteDimensional ℂ (V₀ ⊓ LinearMap.ker (aeval T (p.map (algebraMap ℝ ℂ))) : Submodule ℂ M)) ∧
      ∀ u ∈ U, ∃ e ∈ U ⊓ V₀, ∀ w ∈ V₀, inner ℂ (ι u) (ι w) = inner ℂ (ι e) (ι w)) :
    U ⊔ orthRel ι Vc U = Vc := by
  refine sup_orthRel_eq hU fun v hv => ?_
  obtain ⟨V₀, hV₀V, hvV₀, hV₀T, hfin, havg⟩ := h v hv
  obtain ⟨p, hpv, hpfin⟩ := hfin v hvV₀
  refine ⟨V₀ ⊓ LinearMap.ker (aeval T (p.map (algebraMap ℝ ℂ))), inf_le_left.trans hV₀V, hpfin,
    ⟨hvV₀, hpv⟩, fun u hu => ?_⟩
  obtain ⟨e, ⟨heU, heV₀⟩, he⟩ := havg u hu
  obtain ⟨q, hqe, hqfin⟩ := hfin e heV₀
  set Z : Submodule ℂ M := U ⊓ (V₀ ⊓ LinearMap.ker (aeval T (q.map (algebraMap ℝ ℂ)))) with hZ
  have : FiniteDimensional ℂ Z := Submodule.finiteDimensional_of_le (inf_le_right : Z ≤ _)
  have hZT : ∀ z ∈ Z, T z ∈ Z := by
    rintro z ⟨hzU, hzV₀, hzk⟩
    refine ⟨hUT z hzU, hV₀T z hzV₀, ?_⟩
    show T z ∈ LinearMap.ker _
    rw [LinearMap.mem_ker, ← PeterssonComplement.apply_aeval_comm,
      LinearMap.mem_ker.1 (hzk : z ∈ LinearMap.ker _), map_zero]
  obtain ⟨m, ⟨hmU, hmV₀, -⟩, hmk, hm⟩ := exists_apply_eq_zero_inner_eq_rel hinj hTV hT p Z
    (fun z hz => hV₀V hz.2.1) hZT (⟨heU, heV₀, hqe⟩ : e ∈ Z)
  exact ⟨m, ⟨hmU, hmV₀, hmk⟩, fun w ⟨hwV₀, hwk⟩ => (he w hwV₀).trans (hm w (hV₀V hwV₀) hwk)⟩
end GroundTheory.Automorphic.AutomorphicForm
