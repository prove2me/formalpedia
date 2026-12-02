-- Prove2me | solution 1 for DeGiorgi.smallBall_subset_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:46.607561+00:00
-- url     : https://prove2.me/submissions/77a76d13-dbdd-4bb2-814b-1b074182c607

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_d6.hex_f4.Thm_DeGiorgi_ball_half_subset_unitBall


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {c : E} (hc : c ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    {r : ℝ} (hr : r ≤ (1 / 4 : ℝ)) :
    Metric.ball c r ⊆ Metric.ball (0 : E) 1 := by
  refine Set.Subset.trans ?_ (ball_half_subset_unitBall hc)
  exact Metric.ball_subset_ball (by linarith)
end DeGiorgi
