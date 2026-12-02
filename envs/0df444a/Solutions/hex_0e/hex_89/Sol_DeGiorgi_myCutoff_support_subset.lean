-- Prove2me | solution 1 for DeGiorgi.myCutoff_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:48:02.040204+00:00
-- url     : https://prove2.me/submissions/80aab0b5-1d88-44ce-860a-67dad38dc04b

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
import Theorems.hex_89.hex_9d.Thm_DeGiorgi_myCutoff_eq_zero

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution (x₀ : E) {r R : ℝ} (hrR : r < R) :
    tsupport (myCutoff x₀ r R) ⊆ Metric.closedBall x₀ R := by
  apply closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  contrapose! hx
  simp only [mem_support, ne_eq, not_not]
  exact myCutoff_eq_zero hrR hx
end DeGiorgi
