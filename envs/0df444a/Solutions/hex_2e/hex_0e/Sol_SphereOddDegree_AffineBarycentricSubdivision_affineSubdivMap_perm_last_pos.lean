-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_perm_last_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:37:27.745134+00:00
-- url     : https://prove2.me/submissions/51399da0-5e95-4889-b846-1100c0e8cb6b

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Theorems.hex_12.hex_b2.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_perm_last

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (hr : 0 < x (Fin.last n)) :
    0 < affineSubdivMap n pi x (pi (Fin.last n)) := by
  rw [affineSubdivMap_perm_last]
  exact mul_pos hr (by positivity)
end SphereOddDegree.AffineBarycentricSubdivision
