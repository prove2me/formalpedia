-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_uniformMean_pow_le_cb0136e492e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:06:31.713106+00:00
-- url     : https://prove2.me/submissions/d22ba030-2fff-4959-b6cd-efb181eb2977

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm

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
theorem _root_.solution (a : ℕ) : |uniformMean (fun t : ℝ => t ^ a)| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1) (C := 1)
    (f := fun t : ℝ => t ^ a) (fun x hx => ?_)
  · rw [Real.norm_eq_abs] at h
    rw [uniformMean, abs_mul]
    norm_num at h ⊢
    linarith
  · rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hx.1.le, hx.2⟩)
end GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
