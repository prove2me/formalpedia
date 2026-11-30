-- Prove2me | solution 1 for NRR.EMP.powerPartition_covers
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:35:03.986865+00:00
-- url     : https://prove2.me/submissions/9128a607-f64e-453e-a760-1aa05b3d521a

import Mathlib
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram

set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) :
    (K : Set Plane) ⊆ ⋃ i, ((EMP.powerPartition K s hn hK).piece i : Set Plane) :=
  (EMP.powerPartition K s hn hK).covers
end EMP
end NRR
