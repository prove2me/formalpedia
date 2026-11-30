-- Prove2me | Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
-- name    : HumanVerification_CauchyCrofton_PolygonHausdorff
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:24:41.617607+00:00
-- url     : https://prove2.me/theorems/7fff8762-8f48-5141-8040-5c6f25daa9e0
-- title:
--   Polygon Hausdorff
-- statement:
--   Definitions and structural lemmas for Polygon Hausdorff, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonHausdorff.lean

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
def edgeLengthSum (K : Body) (A : AngleSystem) : ℝ :=
  ∑ j ∈ Finset.range A.m, dist (vtx K A (j : ℤ)) (vtx K A ((j : ℤ) + 1))
end HumanVerification.CauchyCrofton


