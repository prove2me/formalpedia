-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary.fullBoundaryPairing_eq_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:35:14.678988+00:00
-- url     : https://prove2.me/submissions/5479cd08-ec59-4d27-bb95-60dc2d5039f0

import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
import Definitions.hex_14.hex_9c.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteSimplexDoubleBoundary
import Definitions.hex_bc.hex_e4.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderBoundary
import Theorems.hex_eb.hex_a3.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_fullBoundaryPairing_eq_base_of_closed
import Theorems.hex_7e.hex_11.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderBoundary_baseChainClosed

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
    (R : Type) [CommRing R] (d : Nat)
    (W : (Fin (d + 1) → Delta d × Set.Icc (0 : Real) 1) → R) :
    fullBoundaryPairing R d W = basePairing R d W :=
  fullBoundaryPairing_eq_base_of_closed R d (baseChainClosed R d) W
end NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderBoundary
