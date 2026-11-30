-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.zero_isInterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:20:29.041366+00:00
-- url     : https://prove2.me/submissions/bd4f85cc-779d-4498-91cf-80922fcc8973

import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Order.Support
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Theorems.hex_41.hex_5f.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_zero_isInterior_toSimplex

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
    (hp : Nat.Prime p) (s : Simplex p (p - 1))
    (w : StandardSimplex (p - 1))
    (hzero : ∀ r, (referenceMap hp).value s w r = 0) :
    StandardSimplex.IsInterior w := by
  exact zero_isInterior_toSimplex hp (simplexToCode hp s) w
    (by rw [toSimplex_simplexToCode hp s]; exact hzero)
end NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
