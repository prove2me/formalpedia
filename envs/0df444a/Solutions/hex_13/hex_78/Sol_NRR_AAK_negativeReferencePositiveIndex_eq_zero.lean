-- Prove2me | solution 1 for NRR.AAK.negativeReferencePositiveIndex_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:36:15.212269+00:00
-- url     : https://prove2.me/submissions/1c445bfe-7202-44bc-9495-cab72fcd5d74

import Definitions.hex_6e.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
import Theorems.hex_97.hex_e2.Thm_NRR_AAK_negativeReferenceCoordinateMap_vertex_neg
import Theorems.hex_56.hex_76.Thm_NRR_FoxNeuwirthOrderComplex_CoordinateAffineVertexMap_positiveLocalZeroIndex_eq_zero_of_vertex_neg
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.AAK
open FoxNeuwirthOrderComplex
variable {p : Nat}
namespace NRR.AAK
theorem _root_.solution
    (hp : Nat.Prime p) :
    AffinePrismObstruction.positiveIndex hp (negativeReferenceCoordinateMap hp) = 0 := by
  funext q
  exact CoordinateAffineVertexMap.positiveLocalZeroIndex_eq_zero_of_vertex_neg
    hp _ (negativeReferenceCoordinateMap_vertex_neg hp) _
end NRR.AAK
