-- Prove2me | Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
-- name    : NRR_FairPartition_Predicates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:04:01.738163+00:00
-- url     : https://prove2.me/theorems/59b14dfc-fbf1-5d88-ad5e-e11c6caf2f98
-- title:
--   Predicates
-- statement:
--   Definitions and structural lemmas for Predicates, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/FairPartition/Predicates.lean

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
set_option autoImplicit true
namespace NRR
namespace ConvexPartition
variable {K : Body} {n : ℕ}
def IsFair (P : ConvexPartition K n) : Prop :=
  P.IsEqualArea ∧ P.HasEqualPerimeter
end ConvexPartition
end NRR


