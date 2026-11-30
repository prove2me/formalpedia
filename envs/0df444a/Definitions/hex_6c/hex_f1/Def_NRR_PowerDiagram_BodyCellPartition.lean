-- Prove2me | Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
-- name    : NRR_PowerDiagram_BodyCellPartition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T22:38:59.600262+00:00
-- url     : https://prove2.me/theorems/6cf1264a-fcdd-53a1-a790-40532bfba04e
-- title:
--   Body Cell Partition
-- statement:
--   Definitions and structural lemmas for Body Cell Partition, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCellPartition.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
namespace NRR.PowerDiagram
variable {n : ℕ}
end NRR.PowerDiagram


