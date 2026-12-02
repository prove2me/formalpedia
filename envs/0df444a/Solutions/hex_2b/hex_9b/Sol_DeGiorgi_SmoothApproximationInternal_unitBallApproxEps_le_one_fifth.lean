-- Prove2me | solution 1 for DeGiorgi.SmoothApproximationInternal.unitBallApproxEps_le_one_fifth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:11:32.064231+00:00
-- url     : https://prove2.me/submissions/50691989-c45c-4690-bff5-fcd1be054d93

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
namespace DeGiorgi.SmoothApproximationInternal
theorem _root_.solution (n : ℕ) :
    unitBallApproxEps n ≤ (1 / 5 : ℝ) := by
  unfold unitBallApproxEps
  have hpos : 0 < (n : ℝ) + 5 := by positivity
  field_simp [hpos.ne']
  nlinarith
end DeGiorgi.SmoothApproximationInternal
