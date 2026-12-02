-- Prove2me | solution 1 for DeGiorgi.C_harnack_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:38.775361+00:00
-- url     : https://prove2.me/submissions/7f68f8b2-f9fa-4918-aa22-ee0d2351e27a

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_72.hex_f9.Thm_DeGiorgi_one_le_localMoserBase
import Theorems.hex_f4.hex_4c.Thm_DeGiorgi_one_le_localWeakHarnackBase
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ)) :
    0 ≤ C_harnack d := by
  unfold C_harnack
  have hcoeff_nonneg : 0 ≤ ((d : ℝ) - 2) / ((d : ℝ) - 1) := by
    have hnum_nonneg : 0 ≤ (d : ℝ) - 2 := by
      linarith
    have hden_nonneg : 0 ≤ (d : ℝ) - 1 := by
      linarith
    exact div_nonneg hnum_nonneg hden_nonneg
  have hlogM_nonneg :
      0 ≤ Real.log (C_Moser d * (((d : ℝ) - 1) ^ (d : ℝ)) * ((4 : ℝ) ^ (d : ℝ))) := by
    simpa [localMoserBase] using Real.log_nonneg (one_le_localMoserBase (d := d) hd)
  have hlogW_nonneg :
      0 ≤ Real.log (C_weakHarnack_of d * ((d : ℝ) ^ (weak_harnack_decay_exp d))) := by
    simpa [localWeakHarnackBase] using Real.log_nonneg (one_le_localWeakHarnackBase (d := d) hd)
  have hd_nonneg : 0 ≤ (d : ℝ) := by positivity
  refine mul_nonneg (by norm_num) ?_
  exact add_nonneg (add_nonneg (mul_nonneg hcoeff_nonneg hlogM_nonneg) hd_nonneg) hlogW_nonneg
end DeGiorgi
