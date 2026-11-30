-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.chart_time_affine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:56.347133+00:00
-- url     : https://prove2.me/submissions/167d1392-70cf-42ea-8eac-8618924b3bf0

import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
theorem _root_.solution
    (d : Nat) (q : Cell d) (w : Delta (d + 1)) :
    (chart d q w).2.1 =
      ∑ i : Fin (d + 2), w i * (vertex d q i).2.1 := rfl
end NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
