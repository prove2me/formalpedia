-- Prove2me | Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
-- name    : NRR_EMP_PowerPartitionPerimeter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T10:33:18.576722+00:00
-- url     : https://prove2.me/theorems/f33cdf9d-46e8-5de1-b36a-57eee7072941
-- title:
--   Power Partition Perimeter
-- statement:
--   Definitions and structural lemmas for Power Partition Perimeter, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PowerPartitionPerimeter.lean

import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR
variable {n : ℕ}
noncomputable def EMP.powerPartitionPerimeterVec
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) :
    Fin n → ℝ :=
  (EMP.powerPartition K s hn hK).perimeterVec
noncomputable def EMP.powerPartitionAveragePerimeter
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) : ℝ :=
  (EMP.powerPartition K s hn hK).averagePerimeter
noncomputable def EMP.powerPartitionPerimeterDeviation
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) :
    Fin n → ℝ :=
  (EMP.powerPartition K s hn hK).perimeterDeviation
end NRR


