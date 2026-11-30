-- Prove2me | Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
-- name    : NRR_PowerDiagram_BodyCells
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T22:32:02.087011+00:00
-- url     : https://prove2.me/theorems/24f5321d-1ea0-5b58-bd55-2b6737dbe1ed
-- title:
--   Body Cells
-- statement:
--   Definitions and structural lemmas for Body Cells, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/BodyCells.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_08.hex_ae.Thm_NRR_Halfspace_convex
import Theorems.hex_22.hex_bb.Thm_NRR_PowerDiagram_cell_convex
import Theorems.hex_99.hex_94.Thm_NRR_PowerDiagram_cell_isClosed

set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
namespace NRR.PowerDiagram
variable {n : ℕ}
def bodyCellSet (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    Set Plane :=
  (K : Set Plane) ∩ cell s w i
noncomputable def bodyCellArea (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (volume (bodyCellSet K s w i)).toReal
theorem bodyCellSet_convex (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) :
    Convex ℝ (bodyCellSet K s w i) :=
  K.convex.inter (cell_convex s w i)
theorem bodyCellSet_isCompact (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) :
    IsCompact (bodyCellSet K s w i) :=
  K.isCompact.inter_right (cell_isClosed s w i)
noncomputable def bodyCellBody (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) (hInt : (interior (bodyCellSet K s w i)).Nonempty) :
    Geometry.ConvexBody Plane where
  carrier := bodyCellSet K s w i
  convex' := bodyCellSet_convex K s w i
  isCompact' := bodyCellSet_isCompact K s w i
  interior_nonempty' := hInt
end NRR.PowerDiagram


