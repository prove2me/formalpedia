-- Prove2me | solution 1 for DeGiorgi.dyadicBallAverage_step_le_geometric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:58.986427+00:00
-- url     : https://prove2.me/submissions/600e87f3-1812-49ba-8e39-aa76ccfca787

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
import Theorems.hex_b6.hex_68.Thm_DeGiorgi_dyadicBallAverage_step_le_campanato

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
    (_hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R)
    (n : ℕ) :
    dist (dyadicBallAverage u x ρ n) (dyadicBallAverage u x ρ (n + 1))
      ≤ ((2 : ℝ) ^ d * C * ρ ^ α) * ((2 : ℝ) ^ (-α)) ^ n := by
  have hstep := dyadicBallAverage_step_le_campanato hcamp hρ hρR hsub n
  have hrpow :
      (ρ / (2 : ℝ) ^ n) ^ α = ρ ^ α * ((2 : ℝ) ^ (-α)) ^ n := by
    calc
      (ρ / (2 : ℝ) ^ n) ^ α = ρ ^ α / (((2 : ℝ) ^ n) ^ α) := by
        rw [Real.div_rpow hρ.le (by positivity)]
      _ = ρ ^ α / (((2 : ℝ) ^ α) ^ n) := by
        rw [← Real.rpow_natCast_mul (by positivity) n α]
        rw [mul_comm, Real.rpow_mul_natCast (by positivity)]
      _ = ρ ^ α * ((((2 : ℝ) ^ α) ^ n)⁻¹) := by rw [div_eq_mul_inv]
      _ = ρ ^ α * (((2 : ℝ) ^ α)⁻¹) ^ n := by rw [inv_pow]
      _ = ρ ^ α * ((2 : ℝ) ^ (-α)) ^ n := by
          rw [Real.rpow_neg (by positivity)]
  simpa [Real.dist_eq, hrpow, mul_assoc, mul_left_comm, mul_comm] using hstep
end DeGiorgi
