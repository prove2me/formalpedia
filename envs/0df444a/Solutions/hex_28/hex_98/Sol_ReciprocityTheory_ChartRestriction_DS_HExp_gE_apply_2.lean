-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.HExp.gE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:39:56.878084+00:00
-- url     : https://prove2.me/submissions/1bd850c9-ac47-4893-b1f3-157ae434cc26

import Definitions.hex_46.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_HaarExpC
import Definitions.hex_4b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_HaarExpD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HExp
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) (s : GCo ε) : ((gE ε s : gV ε) : Matrix (Fin n) (Fin n) ℂ) = gMat s := by 
  rfl
