-- Prove2me | solution 1 for NRR.EMP.powerPartition_nullOverlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:35:25.449135+00:00
-- url     : https://prove2.me/submissions/5c2b1d7e-5c31-4e17-bc1b-9ce4a8542ebf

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
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area)
    (i j : Fin n) (hij : i ≠ j) :
    volume (((EMP.powerPartition K s hn hK).piece i : Set Plane) ∩
      ((EMP.powerPartition K s hn hK).piece j : Set Plane)) = 0 :=
  (EMP.powerPartition K s hn hK).nullOverlap i j hij
end EMP
end NRR
