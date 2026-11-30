-- Prove2me | solution 2 for NRR.ConvexPartition.isFair_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T19:11:04.697535+00:00
-- url     : https://prove2.me/submissions/15c46013-b3d6-40d8-a6a1-8a1d6fe5e29f

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
set_option autoImplicit true
open NRR
open NRR.ConvexPartition
variable {K : Body} {n : ℕ}

set_option maxHeartbeats 400000 in
theorem solution {P : ConvexPartition K n} :
    P.IsFair ↔ P.IsEqualArea ∧ P.HasEqualPerimeter := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [P.HasEqualPerimeter, P.IsEqualArea, P.IsFair]; done)
  | (simp [P.HasEqualPerimeter, P.IsEqualArea, P.IsFair] <;> ring)
  | (unfold P.HasEqualPerimeter P.IsEqualArea P.IsFair <;> simp)
  | (simp only [P.HasEqualPerimeter, P.IsEqualArea, P.IsFair] <;> rfl)
