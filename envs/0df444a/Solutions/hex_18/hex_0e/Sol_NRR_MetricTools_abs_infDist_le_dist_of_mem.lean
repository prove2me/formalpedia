-- Prove2me | solution 1 for NRR.MetricTools.abs_infDist_le_dist_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:53.935239+00:00
-- url     : https://prove2.me/submissions/d6f5b49c-0746-45e1-8eb7-91247bbc4cd4

import Mathlib
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
import Theorems.hex_55.hex_de.Thm_NRR_MetricTools_infDist_le_dist_of_mem

set_option autoImplicit true
open NRR NRR.MetricTools
variable {Z : Type*} [MetricSpace Z]
namespace NRR.MetricTools
theorem _root_.solution
    {S : Set Z} {z s : Z} (hs : s ∈ S) :
    |Metric.infDist z S| ≤ dist z s := by
  rw [abs_of_nonneg Metric.infDist_nonneg]
  exact Metric.infDist_le_dist_of_mem hs
end NRR.MetricTools
