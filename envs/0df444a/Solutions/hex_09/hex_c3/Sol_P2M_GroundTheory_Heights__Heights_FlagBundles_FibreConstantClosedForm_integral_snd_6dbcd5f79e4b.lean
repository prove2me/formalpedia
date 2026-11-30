-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_snd_6dbcd5f79e4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:21:24.217992+00:00
-- url     : https://prove2.me/submissions/496dd737-741b-42ba-bc3b-15dca05f6b8f

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
import Theorems.hex_e6.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_eval_two_f84f798d189e
import Theorems.hex_63.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_isum_efb450b387f7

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
theorem _root_.solution (g : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    ∫ y in (-1 : ℝ)..1, eval ![x, y] g =
      ∑ d ∈ g.support, g.coeff d * x ^ d 0 * ∫ y in (-1 : ℝ)..1, y ^ d 1 := by
  simp_rw [eval_two]
  rw [isum _ _ _ _ (fun d _ => by fun_prop)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext y
  ring
end GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
