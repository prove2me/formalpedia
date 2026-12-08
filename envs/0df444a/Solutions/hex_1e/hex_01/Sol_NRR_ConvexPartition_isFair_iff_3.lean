-- Prove2me | solution 3 for NRR.ConvexPartition.isFair_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:52.79248+00:00
-- url     : https://prove2.me/submissions/bc53b943-a242-48fe-9d35-9ad47aed06f7

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
set_option autoImplicit true
open NRR
open NRR.ConvexPartition
variable {K : Body} {n : ℕ}
theorem solution {P : ConvexPartition K n} :
    P.IsFair ↔ P.IsEqualArea ∧ P.HasEqualPerimeter := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold P.IsFair; try unfold P.IsEqualArea; try unfold P.HasEqualPerimeter; first | tauto | simp_all | grind | aesop)
