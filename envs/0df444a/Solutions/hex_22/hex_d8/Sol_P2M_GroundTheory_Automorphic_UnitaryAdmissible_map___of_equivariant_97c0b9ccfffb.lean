-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_UnitaryAdmissible_map___of_equivariant_97c0b9ccfffb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:54.550886+00:00
-- url     : https://prove2.me/submissions/7aafd1d5-c843-4c3c-94e8-c05cad4c858d

import Mathlib
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open Module Set GKTensor
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (M : h.GKModule K V) {F : Submodule ℂ V}
    (hF : ∀ k, ∀ v ∈ F, M.σ k v ∈ F) (f : F →ₗ[ℂ] V)
    (hf : ∀ k (v : F), f ⟨M.σ k v, hF k v v.2⟩ = M.σ k (f v)) {Z : h.lieSubalgebra}
    (hZ : ∀ t : ℝ, h.expG (t • h.ofLie Z) ∈ K) (v : F) (hv : M.ρ Z v ∈ F) :
    f ⟨M.ρ Z v, hv⟩ = M.ρ Z (f v) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ψ
  rw [map_sub, sub_eq_zero]
  obtain ⟨ψ', hψ'⟩ := LinearMap.exists_extend (ψ ∘ₗ f)
  have e : ∀ w : F, ψ' w = ψ (f w) := fun w => congrArg (fun g => g w) hψ'
  have h1 := M.hasDerivAt_coeff (h.ofLie Z) hZ ψ' v
  have h2 := M.hasDerivAt_coeff (h.ofLie Z) hZ ψ (f v)
  have e2 : (fun t : ℝ => ψ' (M.σ ⟨h.expG (t • h.ofLie Z), hZ t⟩ v)) =
      fun t => ψ (M.σ ⟨h.expG (t • h.ofLie Z), hZ t⟩ (f v)) := by
    funext t
    rw [← hf ⟨h.expG (t • h.ofLie Z), hZ t⟩ v]
    exact e ⟨_, _⟩
  rw [e2] at h1
  have := h1.unique h2
  rw [← e ⟨_, hv⟩]
  exact this
end GroundTheory.Automorphic.UnitaryAdmissible
