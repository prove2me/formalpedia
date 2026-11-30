-- Prove2me | solution 1 for SphereOddDegree.faceSimplex_pathSimplex_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:22.273215+00:00
-- url     : https://prove2.me/submissions/e8a2c2a5-5dfe-4847-8787-9e9268a5b952

import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Theorems.hex_f3.hex_50.Thm_SphereOddDegree_test_coface1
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
theorem _root_.solution {a b : X} (p : Path a b) :
    AlexanderWhitney.faceSimplex X 0 1 (pathSimplex p) = pointSimplex X a := by
  apply (X.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0))).injective
  ext x
  change p (stdSimplexHomeomorphUnitInterval (cofaceTop 0 1 x)) = a
  rw [test_coface1 x, stdSimplexHomeomorphUnitInterval_zero]
  exact p.source
end SphereOddDegree
