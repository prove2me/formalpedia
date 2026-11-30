-- Prove2me | Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
-- name    : NRR_EMP_PowerCellPositiveArea
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:00:48.232217+00:00
-- url     : https://prove2.me/theorems/a35964f5-8cb7-5acb-b950-813197d2c9f4
-- title:
--   Power Cell Positive Area
-- statement:
--   Definitions and structural lemmas for Power Cell Positive Area, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerCellPositiveArea.lean

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
namespace NRR.PowerDiagram
variable {n : ℕ}
end NRR.PowerDiagram


