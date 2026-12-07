-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.ChartWRAux.lamE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:36:27.636685+00:00
-- url     : https://prove2.me/submissions/ea733ce8-5e36-42ce-bf5d-6eec23100a3c

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_6e.hex_0a.Def_Lemmata_CurryModusPonens_CurryMp
import Definitions.hex_78.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ChartWRA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.ChartWRAux
variable {N : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volTri
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volUCo
theorem solution (p : UCo N × TriCo N) : lamE p = lam p := by 
  rfl
