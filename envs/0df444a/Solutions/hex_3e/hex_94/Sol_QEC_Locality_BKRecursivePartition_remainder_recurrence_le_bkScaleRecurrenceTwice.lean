-- Prove2me | solution 1 for QEC.Locality.BKRecursivePartition.remainder_recurrence_le_bkScaleRecurrenceTwice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T21:12:54.603167+00:00
-- url     : https://prove2.me/submissions/bebc2364-b03b-4ffa-9c4d-389a910e6008

import Definitions.hex_d3.hex_a0.Def_QEC_Locality_SeparatorProfile_Core
import Definitions.hex_55.hex_e7.Def_QEC_Locality_CorrectableRegions_SemanticDistanceErasure
import Definitions.hex_b9.hex_d8.Def_QEC_Locality_CorrectableRegions_CorrectableRegionClosure
import Definitions.hex_ab.hex_05.Def_QEC_Locality_ConnectivityTradeoff_RecursiveSeparator
import Theorems.hex_b9.hex_a3.Thm_QEC_Locality_bkSeparatorRecurrence_le_bkScaleRecurrence
import Theorems.hex_65.hex_75.Thm_QEC_Locality_BKRecursivePartition_remainder_card_le_bkScaleRecurrence

set_option autoImplicit false
noncomputable section
open QEC QEC.Locality
open QEC Semantics Coding
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace QEC.Locality
namespace BKRecursivePartition
theorem _root_.solution
    {G : ConnectivityGraph ι} {d : Nat} {vertices : Finset ι}
    (partition : BKRecursivePartition G d vertices) (r : Nat)
    (hvertices : vertices.card ≤ r) :
    bkSeparatorRecurrence G d partition.remainder ≤ bkScaleRecurrenceTwice G d r := by
  exact bkSeparatorRecurrence_le_bkScaleRecurrence G d partition.remainder
    (bkScaleRecurrence G d r)
    (partition.remainder_card_le_bkScaleRecurrence r hvertices)
end BKRecursivePartition
end QEC.Locality
