-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.rad_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:06:43.849791+00:00
-- url     : https://prove2.me/submissions/0e3c3713-455e-402c-a1aa-480d997ee30e

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_78.hex_56.Thm_HumanVerification_CauchyCrofton_le_rad
import Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
attribute [local simp] NRR.Geometry.norm_circleVec



set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (θ : ℝ) : 0 < rad K θ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  have hmem : (ε / 2) • circleVec θ ∈ (K : Set Point2) := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_circleVec, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ ε / 2)]
    linarith
  have := le_rad (by positivity : (0:ℝ) ≤ ε / 2) hmem
  linarith
end HumanVerification.CauchyCrofton
