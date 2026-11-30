-- Prove2me | Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
-- name    : NRR_EMP_PowerPartitionPieces
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:30:08.449215+00:00
-- url     : https://prove2.me/theorems/3cb7e99e-8e32-5fea-b22e-eeefa6a43b68
-- title:
--   Power Partition Pieces
-- statement:
--   Definitions and structural lemmas for Power Partition Pieces, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPieces.lean

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Theorems.hex_4f.hex_ca.Thm_NRR_EMP_normalizedWeight_isEqualArea
import Theorems.hex_bb.hex_7c.Thm_NRR_PowerDiagram_bodyCellSet_interior_nonempty_of_equalArea

set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
namespace NRR
variable {n : ℕ}
noncomputable def EMP.powerPartitionPiece
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n)
    (hK : 0 < K.area) (i : Fin n) : Geometry.ConvexBody Plane :=
  PowerDiagram.bodyCellBody K s.pts
    (EMP.normalizedWeight K s.pts hn s.injective_pts)
    i
    (PowerDiagram.bodyCellSet_interior_nonempty_of_equalArea K s.pts
      (EMP.normalizedWeight K s.pts hn s.injective_pts) hn hK
      (EMP.normalizedWeight_isEqualArea K s.pts hn s.injective_pts) i)
end NRR


