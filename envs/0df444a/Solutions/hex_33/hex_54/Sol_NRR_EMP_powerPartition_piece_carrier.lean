-- Prove2me | solution 1 for NRR.EMP.powerPartition_piece_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:35:03.042722+00:00
-- url     : https://prove2.me/submissions/692850fe-6543-4d12-9054-ba3c2ab1c8ed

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
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n)
    (hK : 0 < K.area) (i : Fin n) :
    ((EMP.powerPartition K s hn hK).piece i : Set Plane) =
      PowerDiagram.bodyCellSet K s.pts
        (EMP.normalizedWeight K s.pts hn s.injective_pts) i := rfl
end EMP
end NRR
