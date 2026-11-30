-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.upperEndpointMap_horizontal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:30.718213+00:00
-- url     : https://prove2.me/submissions/d5f611ec-93af-4258-8c12-eb7b66c05065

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
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
theorem _root_.solution
    (hp : Nat.Prime p) (sigma : Delta (p - 1) → Realization p) :
    MapIsUpperHorizontal (upperEndpointMap sigma) ∧
      ¬ MapIsLowerHorizontal (upperEndpointMap sigma) := by
  constructor
  · intro i
    rfl
  · intro h
    let i : Fin p := ⟨0, hp.pos⟩
    have hi := h i
    norm_num [upperEndpointMap] at hi
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
