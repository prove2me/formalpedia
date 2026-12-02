-- Prove2me | solution 1 for DeGiorgi.disjoint_ball_zero_one_outerShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:07:07.33587+00:00
-- url     : https://prove2.me/submissions/af2158e7-6696-4463-a65b-6db33410ae5f

import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution :
    Disjoint (Metric.ball (0 : E) 1) (unitBallOuterShell (d := d)) := by
  refine disjoint_left.2 ?_
  intro x hx1 hx2
  rw [Metric.mem_ball, dist_zero_right] at hx1
  exact (not_lt_of_ge (le_of_lt hx2.1)) hx1
end DeGiorgi
