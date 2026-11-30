-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_right_7b895c38edf3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:30.20616+00:00
-- url     : https://prove2.me/submissions/4e524c06-a79d-470d-90ba-7685bc112fbd

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
import Theorems.hex_75.hex_85.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_X_pow_b89d839deb5f
import Theorems.hex_34.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centred_pow_le_624d31eea4aa
import Theorems.hex_02.hex_37.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_centredPrimitive_one_054815d87fae

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
theorem _root_.solution (a : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    |centredPrimitive (Polynomial.X ^ a) c| ≤ 2 * (1 - c) := by
  have hcont : Continuous fun t : ℝ => t ^ a - uniformMean (fun t : ℝ => t ^ a) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) c) (hcont.intervalIntegrable (μ := volume) c 1)
  rw [centredPrimitive_one] at hsplit
  rw [centredPrimitive_X_pow, eq_neg_of_add_eq_zero_left hsplit, abs_neg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := 1) (C := 2)
    (f := fun t : ℝ => t ^ a - uniformMean (fun t : ℝ => t ^ a)) (fun x hx => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hc.2] : (0 : ℝ) ≤ 1 - c)] at h
    exact h
  · rw [Set.uIoc_of_le hc.2] at hx
    exact abs_centred_pow_le a ⟨(hc.1.trans hx.1.le), hx.2⟩
end GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
