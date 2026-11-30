-- Prove2me | solution 1 for MetricCodes.MRRW.lowerEndpointWeight_lt_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:30.949776+00:00
-- url     : https://prove2.me/submissions/678ed854-3435-4fc3-b92f-b3819ac75ef9

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
import Theorems.hex_a6.hex_e7.Thm_MetricCodes_MRRW_lowerEndpointRoot_pos

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.MRRW
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Topology
namespace MetricCodes.MRRW
theorem _root_.solution {δ : ℝ}
    (hhalf : δ < (1 : ℝ) / 2) :
    lowerEndpointWeight δ < (1 : ℝ) / 2 := by
  unfold lowerEndpointWeight
  linarith [lowerEndpointRoot_pos hhalf]
end MetricCodes.MRRW
