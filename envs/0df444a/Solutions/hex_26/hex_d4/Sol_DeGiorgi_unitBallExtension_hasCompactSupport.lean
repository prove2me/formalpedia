-- Prove2me | solution 1 for DeGiorgi.unitBallExtension_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:10:36.065729+00:00
-- url     : https://prove2.me/submissions/62ce08cd-2db0-4ec6-bd91-74641a55c1dd

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Theorems.hex_fc.hex_87.Thm_DeGiorgi_unitBallExtension_eq_zero_of_two_le_norm
section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma unitBallExtension_eq_zero_of_not_mem_closedBall_two {u : E → ℝ} {x : E}
    (hx : x ∉ Metric.closedBall (0 : E) 2) :
    unitBallExtension (d := d) u x = 0 := by
  apply unitBallExtension_eq_zero_of_two_le_norm (d := d)
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  linarith
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution (u : E → ℝ) :
    HasCompactSupport (unitBallExtension (d := d) u) := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : E) 2) isClosed_closedBall
  intro x hx
  exact unitBallExtension_eq_zero_of_not_mem_closedBall_two (d := d) hx
end DeGiorgi
