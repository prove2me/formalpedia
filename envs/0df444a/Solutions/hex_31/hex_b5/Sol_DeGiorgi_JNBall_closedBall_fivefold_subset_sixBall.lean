-- Prove2me | solution 1 for DeGiorgi.JNBall.closedBall_fivefold_subset_sixBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:15:36.196358+00:00
-- url     : https://prove2.me/submissions/6a37c520-310e-4a62-9c80-b6193c19a630

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_29.hex_8d.Def_DeGiorgi_Oscillation_LocalJohnNirenberg

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
namespace JNBall
theorem _root_.solution {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    Metric.closedBall b.center (5 * b.radius) ⊆ Metric.ball x₀ (6 * R) := by
  intro y hy
  have h1 : dist y b.center ≤ 5 * b.radius := Metric.mem_closedBall.1 hy
  have hcR : dist b.center x₀ < R := Metric.mem_ball.1 b.center_mem
  have hdy : dist y x₀ < 5 * b.radius + R :=
    calc dist y x₀ ≤ dist y b.center + dist b.center x₀ := dist_triangle _ _ _
      _ < 5 * b.radius + R := by linarith
  have h6 : 5 * b.radius + R ≤ 6 * R := by linarith [b.radius_le]
  exact Metric.mem_ball.2 (lt_of_lt_of_le hdy h6)
end JNBall
end DeGiorgi
