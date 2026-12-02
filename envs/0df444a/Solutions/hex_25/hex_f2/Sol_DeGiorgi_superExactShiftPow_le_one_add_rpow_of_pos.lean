-- Prove2me | solution 1 for DeGiorgi.superExactShiftPow_le_one_add_rpow_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:11:53.77777+00:00
-- url     : https://prove2.me/submissions/9fb1e7e4-bcce-4f8e-9cb5-1d2fc41b9b62

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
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
set_option maxHeartbeats 200000
namespace DeGiorgi
theorem _root_.solution
    {ε a t : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 < t) :
    superExactShiftPow ε a t ≤ 1 + |t| ^ a := by
  rw [superExactShiftPow_eq_shifted_of_nonneg (ε := ε) (a := a) hε ht.le]
  have hsubadd := Real.rpow_add_le_add_rpow hε.le ht.le ha ha1
  have hεa_le : ε ^ a ≤ 1 := by
    simpa using (Real.rpow_le_rpow hε.le hε_le ha)
  have hta_nonneg : 0 ≤ t ^ a := Real.rpow_nonneg ht.le _
  calc
    (ε + t) ^ a ≤ ε ^ a + t ^ a := hsubadd
    _ ≤ 1 + t ^ a := by linarith
    _ = 1 + |t| ^ a := by rw [abs_of_pos ht]
end DeGiorgi
