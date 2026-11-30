-- Prove2me | Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
-- name    : NRR_PowerDiagram_CellAreaVector
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T22:46:04.030573+00:00
-- url     : https://prove2.me/theorems/ca141145-6430-50b5-8c80-9c6cffa57b68
-- title:
--   Cell Area Vector
-- statement:
--   Definitions and structural lemmas for Cell Area Vector, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaVector.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
namespace NRR.PowerDiagram
variable {n : ℕ}
noncomputable def areaVec
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => bodyCellArea K s w i
end NRR.PowerDiagram


