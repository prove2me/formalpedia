-- Prove2me | solution 3 for GroundTheory.PAdicHodge.Robba.mem_bounded
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:19.721358+00:00
-- url     : https://prove2.me/submissions/bbf7ff56-3a27-4a2e-b184-5d31972757fc

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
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
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
