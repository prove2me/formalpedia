-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_nonneg_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:47.652093+00:00
-- url     : https://prove2.me/submissions/1f0e478d-7e7f-45d9-aa3c-b6dc2dc8ca91

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_51.hex_9d.Thm_DeGiorgi_moserExactInput_nonneg_of_nonneg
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
namespace DeGiorgi
theorem _root_.solution
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (hp : 1 < p) :
    0 ≤ moserExactRegTestPow ε N p t := by
  dsimp [moserExactRegTestPow]
  refine sub_nonneg.mpr ?_
  refine Real.rpow_le_rpow (by linarith) ?_ (by linarith)
  have hinput_nonneg :
      0 ≤ moserExactInput ε N t :=
    moserExactInput_nonneg_of_nonneg (ε := ε) (N := N) hε hN ht0
  linarith
end DeGiorgi
