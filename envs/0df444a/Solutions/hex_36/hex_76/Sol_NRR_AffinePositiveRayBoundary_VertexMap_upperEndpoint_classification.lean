-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.upperEndpoint_classification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:33:49.963146+00:00
-- url     : https://prove2.me/submissions/871fa955-da00-4441-80bc-6f403d84c054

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
theorem _root_.solution
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0) :
    cofactorDirection hp V (upperEndpointIndex hp V hregular w) < 0 ∧
      lineCoordinate hp V w (upperParameter hp V hregular w)
          (upperEndpointIndex hp V hregular w) = 0 ∧
      ∀ j : Fin (p + 1),
        lineCoordinate hp V w (upperParameter hp V hregular w) j = 0 →
          j = upperEndpointIndex hp V hregular w :=
  ⟨upperEndpointIndex_neg hp V hregular w,
    upperEndpoint_coordinate_eq_zero hp V hregular w,
    upperEndpoint_unique_zero hp V hregular hcodim w hw⟩
end NRR.AffinePositiveRayBoundary.VertexMap
