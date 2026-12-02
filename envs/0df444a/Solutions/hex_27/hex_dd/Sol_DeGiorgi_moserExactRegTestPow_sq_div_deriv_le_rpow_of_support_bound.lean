-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_sq_div_deriv_le_rpow_of_support_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:49:37.500162+00:00
-- url     : https://prove2.me/submissions/d058bf03-075c-4bc4-928b-0d6f711f08e5

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_55.hex_c7.Thm_DeGiorgi_moserExactRegTestPow_sq_div_deriv_le_rpow_of_nonneg_lt_N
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
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {ε N p : ℝ} {u : E → ℝ} {x : E}
    (hε : 0 < ε) (hp : 1 < p)
    (hbound : max (u x) 0 < N) :
    (moserExactRegTestPow ε N p (max (u x) 0)) ^ 2 /
        deriv (moserExactRegTestPow ε N p) (max (u x) 0) ≤
      (ε + |max (u x) 0|) ^ p / (p - 1) := by
  have hbase :=
    moserExactRegTestPow_sq_div_deriv_le_rpow_of_nonneg_lt_N
      (ε := ε) (N := N) (p := p) (t := max (u x) 0)
      hε hp (le_max_right _ _) hbound
  simpa [abs_of_nonneg (show (0 : ℝ) ≤ max (u x) 0 by exact le_max_right _ _)] using hbase
end DeGiorgi
