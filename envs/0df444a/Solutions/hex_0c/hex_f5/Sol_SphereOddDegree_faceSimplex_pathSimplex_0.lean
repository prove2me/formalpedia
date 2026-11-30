-- Prove2me | solution 1 for SphereOddDegree.faceSimplex_pathSimplex_0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:20.900757+00:00
-- url     : https://prove2.me/submissions/23f8495f-382e-48cd-a49c-582aa61aef92

import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
import Theorems.hex_58.hex_f4.Thm_SphereOddDegree_test_coface0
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
    AlexanderWhitney.faceSimplex X 0 0 (pathSimplex p) = pointSimplex X b := by
  apply (X.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0))).injective
  ext x
  change p (stdSimplexHomeomorphUnitInterval (cofaceTop 0 0 x)) = b
  rw [test_coface0 x, stdSimplexHomeomorphUnitInterval_one]
  exact p.target
end SphereOddDegree
