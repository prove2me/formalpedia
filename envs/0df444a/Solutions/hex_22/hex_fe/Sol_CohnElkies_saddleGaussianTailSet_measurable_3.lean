-- Prove2me | solution 3 for CohnElkies.saddleGaussianTailSet_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:03.285566+00:00
-- url     : https://prove2.me/submissions/55be2776-188a-42ea-9d71-2cbb085cd16b

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
theorem solution (R : ℝ) :
    MeasurableSet (saddleGaussianTailSet R) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold saddleGaussianTailSet; first | fun_prop | continuity | measurability | simp_all | aesop)
