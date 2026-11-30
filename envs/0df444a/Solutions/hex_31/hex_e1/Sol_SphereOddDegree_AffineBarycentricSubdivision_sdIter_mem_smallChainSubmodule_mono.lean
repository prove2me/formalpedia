-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.sdIter_mem_smallChainSubmodule_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:34:09.71767+00:00
-- url     : https://prove2.me/submissions/84dd978e-de9c-4f9b-a7dc-6552f4680c1c

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Theorems.hex_6b.hex_06.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIter_maps_smallChainSubmodule
import Theorems.hex_be.hex_fa.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_add

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (R : Type) [CommRing R]
    (𝒰 : OpenCoverData X) {N M n : ℕ} (hNM : N ≤ M) {c : singularChainGroup R X n}
    (hc : barycentricSubdivisionIterLinearMap R X N n c ∈ smallChainSubmodule R X 𝒰 n) :
    barycentricSubdivisionIterLinearMap R X M n c ∈ smallChainSubmodule R X 𝒰 n := by
  have heq : M = (M - N) + N := (Nat.sub_add_cancel hNM).symm
  rw [heq, barycentricSubdivisionIterLinearMap_add]
  exact barycentricSubdivisionIter_maps_smallChainSubmodule R 𝒰 (M - N) n _ hc
end SphereOddDegree.AffineBarycentricSubdivision
