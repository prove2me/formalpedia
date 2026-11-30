-- Prove2me | solution 1 for NRR.TopBottomSeparator.signedDistance_neg_of_mem_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:23.773318+00:00
-- url     : https://prove2.me/submissions/5f298dc3-df58-4ac7-b8d4-13708f39f0f7

import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Theorems.hex_d9.hex_48.Thm_NRR_MetricTools_infDist_pos_of_not_mem
import Theorems.hex_b7.hex_c7.Thm_NRR_TopBottomSeparator_carrier_nonempty
import Theorems.hex_b2.hex_e0.Thm_NRR_TopBottomSeparator_not_mem_carrier_of_mem_lower


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [MetricSpace X] [Nonempty X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X)
    {z : X × SignedInterval}
    (hz : z ∈ S.lower) :
    S.signedDistance z < 0 := by
  classical
  have hnc : z ∉ S.carrier := S.not_mem_carrier_of_mem_lower hz
  have hpos : 0 < Metric.infDist z S.carrier :=
    NRR.MetricTools.infDist_pos_of_not_mem S.isClosed_carrier S.carrier_nonempty hnc
  unfold signedDistance
  rw [if_pos hz]
  exact neg_neg_iff_pos.2 hpos
end NRR.TopBottomSeparator
