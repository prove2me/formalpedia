-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.delete_sideTuple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:27.181186+00:00
-- url     : https://prove2.me/submissions/a397897e-77b6-46f5-83ee-c226603b3ad4

import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary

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
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open EquivariantPrismNonhorizontalCancellation
open EquivariantPrismStableRelativeBoundary.FiniteSimplexDoubleBoundary
namespace NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
theorem _root_.solution
    (d : Nat) (k : Fin (d + 2))
    (v : Fin (d + 2) → Delta d × Set.Icc (0 : Real) 1)
    (j : Fin (d + 2)) :
    sideTuple d k (deleteTuple v j) =
      fun i : Fin (d + 1) =>
        RelativeSubdivisionCylinderCombinatorics.sidePoint d k
          (v (j.succAbove i)) := by
  rfl
end NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
