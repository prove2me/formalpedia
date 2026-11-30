-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement.liftFacePermutation_eq_lastFaceEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:08.490972+00:00
-- url     : https://prove2.me/submissions/f90150b1-52a1-4265-a041-39067d38f64a

import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
import Definitions.hex_dc.hex_4e.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointFaceRefinement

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
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismHorizontalEndpointIdentification
open RefinedAffineMap
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement
theorem _root_.solution
    (n : Nat) (j : Fin (n + 2)) (pi : Equiv.Perm (Fin (n + 1))) :
    liftFacePermutation n j pi = lastFaceEquiv n (j, pi) := rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointFaceRefinement
