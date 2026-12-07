-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.real_UJ_eq_UJ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:15:02.139777+00:00
-- url     : https://prove2.me/submissions/42081890-9582-483d-988b-567b8c03c675

import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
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
theorem solution (ε : Fin n → Bool) : Formalism.REAL.UJ ε = UJ ε := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
