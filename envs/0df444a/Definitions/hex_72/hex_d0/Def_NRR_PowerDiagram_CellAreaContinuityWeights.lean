-- Prove2me | Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
-- name    : NRR_PowerDiagram_CellAreaContinuityWeights
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T22:39:23.058722+00:00
-- url     : https://prove2.me/theorems/72d01afd-9515-58ab-9a35-cce53730e314
-- title:
--   Cell Area Continuity Weights
-- statement:
--   Definitions and structural lemmas for Cell Area Continuity Weights, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaContinuityWeights.lean

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open scoped RealInnerProductSpace
namespace NRR.PowerDiagram
variable {n : ℕ}
end NRR.PowerDiagram


