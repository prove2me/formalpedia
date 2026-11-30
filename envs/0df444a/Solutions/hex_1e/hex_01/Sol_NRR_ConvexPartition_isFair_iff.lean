-- Prove2me | solution 1 for NRR.ConvexPartition.isFair_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:31.100697+00:00
-- url     : https://prove2.me/submissions/33217197-14c4-47a3-993d-d75c4779cd4b

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates

set_option autoImplicit true
open NRR
open NRR.ConvexPartition
variable {K : Body} {n : ℕ}
namespace NRR.ConvexPartition
theorem _root_.solution {P : ConvexPartition K n} :
    P.IsFair ↔ P.IsEqualArea ∧ P.HasEqualPerimeter := Iff.rfl
end NRR.ConvexPartition
