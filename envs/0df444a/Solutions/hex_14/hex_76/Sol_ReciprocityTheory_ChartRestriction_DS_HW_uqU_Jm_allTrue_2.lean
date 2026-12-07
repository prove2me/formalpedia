-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.HW.uqU_Jm_allTrue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:13:24.114742+00:00
-- url     : https://prove2.me/submissions/20a2a600-3fe0-4514-9189-1589189866f5

import Definitions.hex_7b.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHC
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
theorem solution (k : ℕ) : Jm (fun _ : Fin k => true) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
