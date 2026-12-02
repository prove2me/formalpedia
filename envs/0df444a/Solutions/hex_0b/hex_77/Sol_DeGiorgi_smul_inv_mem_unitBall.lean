-- Prove2me | solution 1 for DeGiorgi.smul_inv_mem_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:48:00.119468+00:00
-- url     : https://prove2.me/submissions/f9f5193a-0956-4473-99cb-278b38d25ec0

import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
import Definitions.hex_dc.hex_bf.Def_DeGiorgi_UnitBallApproximationCore_Rescaling

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {lam : ℝ} (hlam : 1 < lam) {x : E}
    (hx : x ∈ Metric.ball (0 : E) 1) :
    lam⁻¹ • x ∈ Metric.ball (0 : E) 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
  have hinv_lt_one : lam⁻¹ < 1 := by
    exact inv_lt_one_of_one_lt₀ hlam
  have hmul : lam⁻¹ * ‖x‖ ≤ ‖x‖ := by
    exact mul_le_of_le_one_left (norm_nonneg x) hinv_lt_one.le
  exact lt_of_le_of_lt hmul hx
end DeGiorgi
