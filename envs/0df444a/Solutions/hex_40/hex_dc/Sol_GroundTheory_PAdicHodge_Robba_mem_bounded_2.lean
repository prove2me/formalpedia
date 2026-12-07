-- Prove2me | solution 2 for GroundTheory.PAdicHodge.Robba.mem_bounded
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:11:53.738195+00:00
-- url     : https://prove2.me/submissions/aa2d0d26-3f0c-4f03-bcfb-d7f8d501d4a1

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Robba
theorem solution {f : Robba K} :
    f ∈ bounded K ↔ BddAbove (Set.range fun n => ‖f.coeff n‖) := by 
  exact Iff.rfl
