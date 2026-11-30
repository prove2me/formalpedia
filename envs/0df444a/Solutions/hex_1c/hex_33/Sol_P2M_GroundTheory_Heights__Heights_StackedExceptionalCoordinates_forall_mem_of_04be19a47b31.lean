-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_forall_mem_of_04be19a47b31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:56:19.767494+00:00
-- url     : https://prove2.me/submissions/b0a978ee-5a8a-4e9b-aa6d-8a92e8e08eee

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
import Theorems.hex_32.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_decomp_3dc8e05e4f35


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
theorem _root_.solution (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) {m : ℕ} {g : Fin m → Fin i → K}
    (hg : Submodule.span (𝓞 K) (Set.range g) = F'.lattice) (𝔪 : Ideal (𝓞 K)) {φ : Fin i → K}
    (hφ : φ ∈ dualLattice F) (h0 : ∀ c : 𝓞 K, algebraMap (𝓞 K) K c = φ ⬝ᵥ y → c ∈ 𝔪)
    (hj : ∀ j, ∀ c : 𝓞 K, algebraMap (𝓞 K) K c = φ ⬝ᵥ g j → c ∈ 𝔪) :
    ∀ x ∈ F.lattice, ∃ c ∈ 𝔪, algebraMap (𝓞 K) K c = φ ⬝ᵥ x := by
  have hF' : ∀ z ∈ F'.lattice, ∃ c ∈ 𝔪, algebraMap (𝓞 K) K c = φ ⬝ᵥ z := by
    intro z hz
    rw [← hg] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hgj : g j ∈ F'.lattice := by
        rw [← hg]
        exact Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := hφ (g j) (hle hgj)
      exact ⟨c, hj j c hc, hc⟩
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, dotProduct_zero]⟩
    | add x z _ _ hx hz =>
      obtain ⟨c, hc, e⟩ := hx
      obtain ⟨d, hd, f⟩ := hz
      exact ⟨c + d, add_mem hc hd, by rw [map_add, e, f, dotProduct_add]⟩
    | smul μ x _ hx =>
      obtain ⟨c, hc, e⟩ := hx
      exact ⟨μ * c, 𝔪.mul_mem_left μ hc, by
        rw [map_mul, e, ← algebraMap_smul K μ x, dotProduct_smul, smul_eq_mul]⟩
  intro x hx
  obtain ⟨z, hz, ν, rfl⟩ := exists_decomp hle hcov hyF hy hx
  obtain ⟨c, hc, e⟩ := hF' z hz
  obtain ⟨d, hd⟩ := hφ y hyF
  exact ⟨c + ν * d, add_mem hc (𝔪.mul_mem_left ν (h0 d hd)), by
    rw [map_add, map_mul, e, hd, dotProduct_add, ← algebraMap_smul K ν y, dotProduct_smul, smul_eq_mul]⟩
end GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
