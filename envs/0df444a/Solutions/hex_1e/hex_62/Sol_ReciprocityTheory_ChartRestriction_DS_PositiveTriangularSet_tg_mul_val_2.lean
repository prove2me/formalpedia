-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.tg_mul_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:47.971722+00:00
-- url     : https://prove2.me/submissions/1ae351a0-0cf9-4148-ab7d-241c46bbfe38

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
theorem solution (a b : TG N) : (a * b).1 = triCoOf (upMat b.1 * upMat a.1) := by 
  rfl
