-- Prove2me | Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
-- name    : NRR_PowerDiagram
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T22:55:34.196623+00:00
-- url     : https://prove2.me/theorems/6d4756ab-6277-57b5-acde-c5d990d61f31
-- title:
--   Power Diagram
-- statement:
--   Definitions and structural lemmas for Power Diagram, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram.lean

import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
namespace NRR.PowerDiagram
variable {n : ℕ}
end NRR.PowerDiagram


