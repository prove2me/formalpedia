-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centred_pow_le_624d31eea4aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:16:50.083458+00:00
-- url     : https://prove2.me/submissions/c2a20819-f0ed-4999-b979-8a96e5694c5f

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
import Theorems.hex_3a.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_uniformMean_pow_le_cb0136e492e0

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
theorem _root_.solution (a : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖x ^ a - uniformMean (fun t : ℝ => t ^ a)‖ ≤ 2 := by
  have h1 : |x ^ a| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)
  have h2 := abs_uniformMean_pow_le a
  rw [Real.norm_eq_abs]
  calc |x ^ a - uniformMean (fun t : ℝ => t ^ a)|
      ≤ |x ^ a| + |uniformMean (fun t : ℝ => t ^ a)| := abs_sub _ _
    _ ≤ 2 := by linarith
end GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
