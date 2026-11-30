-- Prove2me | solution 1 for SphereOddDegree.pointSimplex_singularSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:29.976899+00:00
-- url     : https://prove2.me/submissions/e292164d-f684-4658-9a07-452877487b58

import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Theorems.hex_5f.hex_58.Thm_SphereOddDegree_AffineBarycentricSubdivision_delta0_subsingleton
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] SphereOddDegree.RP.hom_ext



set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
variable {X : TopCat.{0}}
namespace SphereOddDegree
theorem _root_.solution (σ : singularSimplices X 0) :
    pointSimplex X ((singularSimplexAsContinuousMap X 0 σ) (stdSimplex.vertex 0)) = σ := by
  apply (X.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0))).injective
  ext x
  have : x = stdSimplex.vertex 0 := delta0_subsingleton x (stdSimplex.vertex 0)
  rw [this]
  rfl
end SphereOddDegree
