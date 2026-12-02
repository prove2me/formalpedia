-- Prove2me | solution 1 for DeGiorgi.superExactShiftReg_deriv_abs_le_inv_rpow_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:15:39.001608+00:00
-- url     : https://prove2.me/submissions/5e615b6b-5bd0-4a79-ada1-1c29dd3b7ff7

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
namespace DeGiorgi
theorem _root_.solution
    {ε q t : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) (ht : 0 < t) :
    |deriv (superExactShiftReg ε (-q)) t| ≤ q * |t⁻¹| ^ (q + 1) := by
  have hderiv :
      deriv (superExactShiftReg ε (-q)) t =
        (-q) * (ε + t) ^ (-q - 1) := by
    rw [superExactShiftReg_deriv_eq_shifted (ε := ε) (a := -q) hε ht]
  have hpow_nonneg : 0 ≤ (ε + t) ^ (-q - 1) := by
    exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ε + t) _
  have hpow_le : (ε + t) ^ (-q - 1) ≤ |t⁻¹| ^ (q + 1) := by
    have hle : (ε + t) ^ (-q - 1) ≤ t ^ (-q - 1) := by
      exact Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
    have heq : t ^ (-q - 1) = |t⁻¹| ^ (q + 1) := by
      rw [abs_of_pos (inv_pos.mpr ht)]
      rw [show (-q - 1 : ℝ) = -(q + 1) by ring, Real.rpow_neg ht.le]
      rw [Real.inv_rpow ht.le]
    exact hle.trans_eq heq
  calc
    |deriv (superExactShiftReg ε (-q)) t|
        = q * (ε + t) ^ (-q - 1) := by
            rw [hderiv, abs_mul, abs_of_nonpos (by linarith), abs_of_nonneg hpow_nonneg]
            ring
    _ ≤ q * |t⁻¹| ^ (q + 1) := by
          exact mul_le_mul_of_nonneg_left hpow_le hq
end DeGiorgi
