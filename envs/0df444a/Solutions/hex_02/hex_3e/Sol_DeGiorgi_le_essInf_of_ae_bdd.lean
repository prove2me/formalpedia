-- Prove2me | solution 1 for DeGiorgi.le_essInf_of_ae_bdd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:45:06.370719+00:00
-- url     : https://prove2.me/submissions/c27c3f5c-5813-4258-9b72-dd4f03b7b002

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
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
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {μ : Measure E} (hμ : μ ≠ 0)
    {u : E → ℝ} {c C : ℝ}
    (hlow : ∀ᵐ x ∂ μ, c ≤ u x)
    (hupp : ∀ᵐ x ∂ μ, u x ≤ C) :
    c ≤ essInf u μ := by
  rw [essInf_eq_sSup]
  refine le_csSup ?_ ?_
  · refine ⟨C, ?_⟩
    intro a ha
    by_contra hCa
    have hC_lt : C < a := lt_of_not_ge hCa
    have hlt : ∀ᵐ x ∂ μ, u x < a := by
      filter_upwards [hupp] with x hx
      linarith
    have ha_ae : ∀ᵐ x ∂ μ, ¬ u x < a := by
      change μ {x | u x < a} = 0 at ha
      rw [ae_iff]
      simpa using ha
    have hfalse : ∀ᵐ x ∂ μ, False := by
      filter_upwards [hlt, ha_ae] with x hx hx'
      exact hx' hx
    rw [ae_iff] at hfalse
    have hzero : μ Set.univ = 0 := by
      simpa using hfalse
    exact hμ (Measure.measure_univ_eq_zero.mp hzero)
  · change μ {x | u x < c} = 0
    simpa [ae_iff, not_lt] using hlow
end DeGiorgi
