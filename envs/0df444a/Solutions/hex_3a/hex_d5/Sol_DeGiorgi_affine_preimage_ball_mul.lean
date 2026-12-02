-- Prove2me | solution 1 for DeGiorgi.affine_preimage_ball_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:18:20.15457+00:00
-- url     : https://prove2.me/submissions/76ccd570-4e62-48d3-849a-786cdf5dede6

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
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
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    (fun z : E => x₀ + R • z) ⁻¹' Metric.ball x₀ (R * ρ) = Metric.ball (0 : E) ρ := by
  ext z
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
  constructor
  · intro hz
    have hsub : x₀ + R • z - x₀ = R • z := by
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hR.le] at hz
    have hiff : R * ‖z‖ < R * ρ ↔ ‖z‖ < ρ := by
      constructor
      · intro hh
        nlinarith
      · intro hh
        nlinarith
    simpa [sub_zero] using hiff.mp hz
  · intro hz
    have hsub : x₀ + R • z - x₀ = R • z := by
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hR.le]
    have hiff : R * ‖z‖ < R * ρ ↔ ‖z‖ < ρ := by
      constructor
      · intro hh
        nlinarith
      · intro hh
        nlinarith
    have hz' : ‖z‖ < ρ := by
      simpa [sub_zero] using hz
    exact hiff.mpr hz'
end DeGiorgi
