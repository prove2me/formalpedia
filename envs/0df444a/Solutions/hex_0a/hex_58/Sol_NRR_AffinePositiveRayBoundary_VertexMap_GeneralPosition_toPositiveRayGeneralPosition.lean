-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.GeneralPosition.toPositiveRayGeneralPosition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:07.604828+00:00
-- url     : https://prove2.me/submissions/a444058a-36dd-4b40-abec-c2dee068c655

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open NRR.AffinePositiveRayBoundary
variable {p : Nat}
open NRR.AffinePositiveRayBoundary.VertexMap
namespace NRR.AffinePositiveRayBoundary.VertexMap
namespace GeneralPosition
theorem _root_.solution
    {hp : Nat.Prime p} {V : VertexMap p}
    (hgp : GeneralPosition hp V) : PositiveRayGeneralPosition hp V where
  facetRegular := hgp.facetRegular
  avoidsPositiveRayCodimTwo := by
    intro w i j hij hdev hmean
    exact hgp.avoidsCodimTwo w i j hij hdev
  avoidsOrigin := hgp.avoidsOrigin
end GeneralPosition
end NRR.AffinePositiveRayBoundary.VertexMap
