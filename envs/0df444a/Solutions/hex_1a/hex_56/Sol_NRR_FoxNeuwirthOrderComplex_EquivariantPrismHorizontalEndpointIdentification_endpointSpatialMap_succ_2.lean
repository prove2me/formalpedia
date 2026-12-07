-- Prove2me | solution 2 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.endpointSpatialMap_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:43:00.59493+00:00
-- url     : https://prove2.me/submissions/02e505e0-f698-4717-af16-72ad84d2fd85

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
open AffinePositiveRayBoundary
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
theorem solution
    (hp : Nat.Prime (p + 1)) (N L : Nat) (q : TopCell hp N)
    (eta : RefinementWord (p + 1) L) :
    endpointSpatialMap hp N L q eta = fun x =>
      RefinedAffineMap.chart hp N q (affineCompMap p L eta x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
