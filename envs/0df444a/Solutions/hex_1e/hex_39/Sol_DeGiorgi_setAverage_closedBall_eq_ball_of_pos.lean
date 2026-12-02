-- Prove2me | solution 1 for DeGiorgi.setAverage_closedBall_eq_ball_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:11.657633+00:00
-- url     : https://prove2.me/submissions/ae0ffa68-a3e3-4a0f-b3cc-3a5578a6cd3f

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_77.hex_f8.Thm_DeGiorgi_closedBall_ae_eq_ball_of_pos

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} (x : E) {r : ℝ} (hr : 0 < r) :
    ⨍ z in Metric.closedBall x r, u z ∂volume = ⨍ z in Metric.ball x r, u z ∂volume := by
  exact MeasureTheory.setAverage_congr (closedBall_ae_eq_ball_of_pos x hr)
end DeGiorgi
