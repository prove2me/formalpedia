-- Prove2me | solution 1 for SphereOddDegree.chainGenerator_sub_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:14:03.874663+00:00
-- url     : https://prove2.me/submissions/7a61e8cb-54af-4d90-90d7-fd87c3a00c97

import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Theorems.hex_0d.hex_06.Thm_SphereOddDegree_chainGenerator_sub_mem_range_of_path
import Theorems.hex_2b.hex_d3.Thm_SphereOddDegree_pointSimplex_singularSimplex

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
variable {X : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution [PathConnectedSpace X] (σ τ : singularSimplices X 0) :
    chainGenerator ℤ X 0 σ - chainGenerator ℤ X 0 τ
      ∈ LinearMap.range (singularBoundary ℤ X 0).hom := by
  let a := (singularSimplexAsContinuousMap X 0 σ) (stdSimplex.vertex 0)
  let b := (singularSimplexAsContinuousMap X 0 τ) (stdSimplex.vertex 0)
  have hσ : σ = pointSimplex X a := (pointSimplex_singularSimplex σ).symm
  have hτ : τ = pointSimplex X b := (pointSimplex_singularSimplex τ).symm
  rw [hσ, hτ]
  have := chainGenerator_sub_mem_range_of_path (PathConnectedSpace.somePath b a)
  exact this
end SphereOddDegree
