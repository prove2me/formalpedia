-- Prove2me | solution 1 for NRR.ConvexPartition.piece_area_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:46.725845+00:00
-- url     : https://prove2.me/submissions/6ac4aebe-ebaa-4903-8026-0326066b747c

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Theorems.hex_af.hex_28.Thm_NRR_Geometry_ConvexBody_area_nonneg


set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.ConvexPartition
namespace NRR.ConvexPartition
theorem _root_.solution {K : Body} {n : ℕ} (P : ConvexPartition K n) (i : Fin n) :
    0 ≤ (P.piece i).area :=
  (P.piece i).area_nonneg
end NRR.ConvexPartition
