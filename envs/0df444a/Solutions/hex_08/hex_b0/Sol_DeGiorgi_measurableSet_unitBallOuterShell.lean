-- Prove2me | solution 1 for DeGiorgi.measurableSet_unitBallOuterShell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:06:23.195787+00:00
-- url     : https://prove2.me/submissions/c8930ca9-a498-4229-a391-541294961fee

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
theorem _root_.solution : MeasurableSet (unitBallOuterShell (d := d)) := by
  unfold unitBallOuterShell
  exact measurableSet_lt measurable_const measurable_norm
    |>.inter (measurableSet_lt measurable_norm measurable_const)
end DeGiorgi
