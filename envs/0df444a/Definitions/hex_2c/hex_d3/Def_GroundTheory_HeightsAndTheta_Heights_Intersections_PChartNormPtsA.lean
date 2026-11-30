-- Prove2me | Definitions.hex_2c.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartNormPtsA
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_PChartNormPtsA
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:48:39.549988+00:00
-- url     : https://prove2.me/theorems/2cd36638-8674-43ba-a0ef-4536c38507fe
-- title:
--   PChart Norm Pts A
-- statement:
--   Definitions and structural lemmas for PChart Norm Pts A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PChartNormPtsA.lean

import Mathlib
import Definitions.hex_da.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsIntersectionFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
namespace ChartNormPts
variable {P : Type*} {Q : Type*} [Fintype Q] {V : Type*}
def homogenise (v : P → V) (f g : Q → V) (F : MvPolynomial Q (MvPolynomial P ℤ)) : MvPolynomial V ℤ :=
  ∑ μ ∈ F.support, rename v (F.coeff μ) * ∏ q, X (f q) ^ μ q * X (g q) ^ (degreeOf q F - μ q)
end ChartNormPts
end GroundTheory.Heights₂.Heights.Inter


