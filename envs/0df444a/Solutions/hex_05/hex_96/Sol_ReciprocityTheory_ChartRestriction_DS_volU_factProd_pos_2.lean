-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.volU_factProd_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:23:53.502649+00:00
-- url     : https://prove2.me/submissions/a1e457ed-2013-4a2b-8526-6aaa141f3e00

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_2a.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_VolUFactProdMulLe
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution (M : ℕ) : (0 : ℝ) < ∏ i ∈ range M, (i.factorial : ℝ) := by 
  first | positivity | simp
