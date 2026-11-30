-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.exists_iteratedSubdivision_chain_mem_smallChains
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:32.898142+00:00
-- url     : https://prove2.me/submissions/626a2b3d-7e3c-450e-b274-4877eb84422b

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Theorems.hex_31.hex_e1.Thm_SphereOddDegree_AffineBarycentricSubdivision_sdIter_mem_smallChainSubmodule_mono
import Theorems.hex_f6.hex_8a.Thm_SphereOddDegree_AffineBarycentricSubdivision_chainGenerator_span_top
import Theorems.hex_93.hex_c7.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_zero
import Theorems.hex_a8.hex_b4.Thm_SphereOddDegree_AffineBarycentricSubdivision_exists_iteratedSubdivision_generator_mem_smallChains


set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (𝒰 : OpenCoverData X) (R : Type) [CommRing R] (n : ℕ) (c : singularChainGroup R X n) :
    ∃ N : ℕ,
      barycentricSubdivisionIterLinearMap R X N n c ∈ smallChainSubmodule R X 𝒰 n := by
  have h_chain_span : Submodule.span R (Set.range (chainGenerator R X n)) = ⊤ :=
    chainGenerator_span_top R n
  have hc : c ∈ Submodule.span R (Set.range (chainGenerator R X n)) := by
    rw [h_chain_span]
    exact Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    exact exists_iteratedSubdivision_generator_mem_smallChains R n σ 𝒰
  | zero =>
    exact ⟨0, by rw [barycentricSubdivisionIterLinearMap_zero]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨Nx, hNx⟩ := hx
    obtain ⟨Ny, hNy⟩ := hy
    refine ⟨max Nx Ny, ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (sdIter_mem_smallChainSubmodule_mono R 𝒰 (le_max_left _ _) hNx)
                           (sdIter_mem_smallChainSubmodule_mono R 𝒰 (le_max_right _ _) hNy)
  | smul a x _ hx =>
    obtain ⟨N, hN⟩ := hx
    refine ⟨N, ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem _ _ hN
end SphereOddDegree.AffineBarycentricSubdivision
