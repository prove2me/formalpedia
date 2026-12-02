-- Prove2me | solution 1 for DeGiorgi.hasCompactSupport_of_tsupport_subset_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:15:32.359539+00:00
-- url     : https://prove2.me/submissions/39f39c34-6402-4aa0-910d-65c0ed4153ea

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Theorems.hex_40.hex_9d.Thm_DeGiorgi_eq_zero_of_not_mem_tsupport

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {f : E → ℝ} {x₀ : E} {s : ℝ}
    (hsub : tsupport f ⊆ Metric.ball x₀ s) :
    HasCompactSupport f := by
  apply HasCompactSupport.intro' (isCompact_closedBall x₀ s) isClosed_closedBall
  intro x hx
  apply eq_zero_of_not_mem_tsupport
  intro hxt
  exact hx <| Metric.ball_subset_closedBall (hsub hxt)
end DeGiorgi
