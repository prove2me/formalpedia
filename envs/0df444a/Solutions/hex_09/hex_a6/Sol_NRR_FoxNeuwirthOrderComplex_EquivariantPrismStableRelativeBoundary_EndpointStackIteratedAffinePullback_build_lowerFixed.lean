-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackIteratedAffinePullback.build_lowerFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:06.11742+00:00
-- url     : https://prove2.me/submissions/669546bd-2407-47f3-a1fe-11348f2f338f

import Definitions.hex_6e.hex_8b.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChartMapCollarRepresentation
import Definitions.hex_03.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionEndpointCollar
import Definitions.hex_e8.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackIteratedAffinePullback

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
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackIteratedAffinePullback
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarAssignmentReverse
open CompatibleRefinedChartHomotopy
open CompatibleChartMapOneStep
open ChartMapCollarRepresentation
open RelativeSubdivisionEndpointCollar
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open ExplicitAffineRelativeCollar.Polynomials
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackIteratedAffinePullback
theorem _root_.solution
    (hp : Nat.Prime p)
    {F : ContinuousCoordinateMap p}
    (A : RegularApproximation hp F) (k : Nat) :
    ∀ s : (positiveWitness hp A.level k).collar.cells.VertexSlot,
      ((positiveWitness hp A.level k).collar.cells.slotPoint s).time.1 = 0 →
        vectorValue hp (positiveWitness hp A.level k).collar.cells
            (build hp A k).assignment
            (sampleVertex hp (positiveWitness hp A.level k).collar.cells s) =
          A.map ((positiveWitness hp A.level k).collar.cells.slotPoint s).spatial :=
  (build hp A k).lowerFixed
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.EndpointStackIteratedAffinePullback
