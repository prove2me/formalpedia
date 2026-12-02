-- Prove2me | solution 1 for DeGiorgi.superExactInv_pow_abs_le_global
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:09:14.516238+00:00
-- url     : https://prove2.me/submissions/43f8c320-f3c7-4a58-a2a2-49ae2ddd6c7c

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    {ε p t : ℝ} (hε : 0 < ε) (hp : 0 ≤ p) :
    |superExactShiftPow ε (-p) t| ≤ (ε / 2) ^ (-p) := by
  dsimp [superExactShiftPow]
  have hinput_lb : -ε / 2 ≤ superExactInput ε t := by
    exact superExactInput_lower_bound (ε := ε) hε (t := t)
  have hbase_lb : ε / 2 ≤ ε + superExactInput ε t := by
    linarith
  have hbase_nonneg : 0 ≤ ε + superExactInput ε t := by
    linarith
  rw [abs_of_nonneg (Real.rpow_nonneg hbase_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ε / 2) hbase_lb (by linarith)
end DeGiorgi
