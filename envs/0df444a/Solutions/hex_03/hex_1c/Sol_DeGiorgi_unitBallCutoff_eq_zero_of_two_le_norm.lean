-- Prove2me | solution 1 for DeGiorgi.unitBallCutoff_eq_zero_of_two_le_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:08:22.828129+00:00
-- url     : https://prove2.me/submissions/96399e31-ce37-481a-8757-a1f9fd859b5b

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {x : E} (hx : 2 ≤ ‖x‖) :
    unitBallCutoff (d := d) x = 0 := by
  unfold unitBallCutoff
  rw [max_eq_right (by linarith), min_eq_right (by positivity)]
end DeGiorgi
