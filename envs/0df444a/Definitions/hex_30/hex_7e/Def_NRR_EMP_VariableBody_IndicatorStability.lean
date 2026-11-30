-- Prove2me | Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
-- name    : NRR_EMP_VariableBody_IndicatorStability
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:30:01.41215+00:00
-- url     : https://prove2.me/theorems/307e26a2-ef03-58be-bd40-b6a0e6f1b085
-- title:
--   Indicator Stability
-- statement:
--   Definitions and structural lemmas for Indicator Stability, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/IndicatorStability.lean

import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000
namespace NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)
end NRR.EMP.VariableBody


