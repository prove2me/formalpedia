-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.hasInteriorZero_iff_selected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:08.719283+00:00
-- url     : https://prove2.me/submissions/04bbc9e0-e718-40b9-9cd5-2a03f7c27c02

import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Order.Support
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators Matrix
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
open MaximalFlagCode TopFlagSubdivision PrimeOrbitCycle
namespace NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
theorem _root_.solution
    (hp : Nat.Prime p) (s : Simplex p (p - 1)) :
    (referenceMap hp).HasInteriorZero s ↔ IsSelected hp s := by
  have hs : toSimplex hp (simplexToCode hp s) = s := toSimplex_simplexToCode hp s
  exact hs ▸ (hasInteriorZero_toSimplex_iff hp (simplexToCode hp s)).trans
    (isSelected_toSimplex_iff hp (simplexToCode hp s)).symm
end NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
