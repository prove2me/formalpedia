-- Prove2me | solution 1 for DeGiorgi.dyadicBallAverage_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:31:31.596971+00:00
-- url     : https://prove2.me/submissions/4bc7c707-fd03-4cff-a7b4-e51decad9472

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_02.hex_01.Thm_DeGiorgi_dyadicBallAverage_step_le_geometric
import Theorems.hex_c1.hex_86.Thm_DeGiorgi_tendsto_dyadicBallAverageLimit

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R)
    (n : ℕ) :
    dist (dyadicBallAverage u x ρ n) (dyadicBallAverageLimit u x ρ)
      ≤ (((2 : ℝ) ^ d * C * ρ ^ α) * ((2 : ℝ) ^ (-α)) ^ n) / (1 - (2 : ℝ) ^ (-α)) := by
  have hq_lt : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by positivity)]
    have h2a : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
    exact inv_lt_one_of_one_lt₀ h2a
  exact dist_le_of_le_geometric_of_tendsto
    (r := (2 : ℝ) ^ (-α)) (C := (2 : ℝ) ^ d * C * ρ ^ α)
    hq_lt (dyadicBallAverage_step_le_geometric hα hcamp hρ hρR hsub)
    (tendsto_dyadicBallAverageLimit hα hcamp hρ hρR hsub) n
end DeGiorgi
