-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.diam_range_affineCompMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:29:58.405759+00:00
-- url     : https://prove2.me/submissions/57f3097f-788f-4043-a50f-2a1a95badaa9

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
import Mathlib
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Theorems.hex_02.hex_b0.Thm_SphereOddDegree_AffineBarycentricSubdivision_range_affineCompMap_val

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Finset
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (n N : ℕ) (ρs : Fin N → Equiv.Perm (Fin (n + 1))) :
    Metric.diam (Set.range (affineCompMap n N ρs))
      = Metric.diam (Set.range (iterVertices n N ρs (stdVerts n))) := by
  rw [ ← isometry_subtype_coe.diam_image ];
  rw [ range_affineCompMap_val, convexHull_diam ]
end SphereOddDegree.AffineBarycentricSubdivision
