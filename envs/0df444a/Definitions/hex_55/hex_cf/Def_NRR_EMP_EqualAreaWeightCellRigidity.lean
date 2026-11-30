-- Prove2me | Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
-- name    : NRR_EMP_EqualAreaWeightCellRigidity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:07:09.165557+00:00
-- url     : https://prove2.me/theorems/55cff3b1-7711-58b6-91b6-570c971c0642
-- title:
--   Equal Area Weight Cell Rigidity
-- statement:
--   Definitions and structural lemmas for Equal Area Weight Cell Rigidity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCellRigidity.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
namespace NRR
variable {n : ℕ}
namespace PowerDiagram
end PowerDiagram
end NRR


