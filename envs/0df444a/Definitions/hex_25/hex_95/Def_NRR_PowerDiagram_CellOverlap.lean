-- Prove2me | Definitions.hex_25.hex_95.Def_NRR_PowerDiagram_CellOverlap
-- name    : NRR_PowerDiagram_CellOverlap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T13:21:34.08216+00:00
-- url     : https://prove2.me/theorems/25953580-9e09-591b-bb23-656f0c532945
-- title:
--   Cell Overlap
-- statement:
--   Definitions and structural lemmas for Cell Overlap, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellOverlap.lean

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
set_option autoImplicit true
open NRR MeasureTheory
open scoped RealInnerProductSpace
namespace NRR.PowerDiagram
variable {n : ℕ}
end NRR.PowerDiagram


