-- Prove2me | solution 2 for PositivityTheory.ThKOwn.SchI.J_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:21.608627+00:00
-- url     : https://prove2.me/submissions/e8c06a87-615d-4520-8328-4965332b07d9

import Mathlib
import Definitions.hex_7f.hex_57.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_JetApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKOwn
open PositivityTheory.ThKOwn.SchI
open scoped ContDiff NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem solution (k j : ℕ) (f : SchwartzMap V ℂ) : J k j f = jet k j f := by 
  rfl
