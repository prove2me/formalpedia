-- Prove2me | solution 1 for GlobalTheory.ExpTypeDense.norm_iteratedFDeriv_comp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:41:51.538539+00:00
-- url     : https://prove2.me/submissions/526f1045-f53b-46ab-a8e6-ce602c415fad

import Mathlib
import Definitions.hex_11.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseAnalyticGrowthSchwartz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
open scoped FourierTransform SchwartzMap
open MeasureTheory
open GlobalTheory GlobalTheory.ExpTypeDense
namespace GlobalTheory.ExpTypeDense
theorem _root_.solution {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : V →L[ℝ] E) {f : E → ℂ} {j : ℕ}
    (hf : ContDiff ℝ j f) (y : V) :
    ‖iteratedFDeriv ℝ j (f ∘ T) y‖ ≤ ‖iteratedFDeriv ℝ j f (T y)‖ * ‖T‖ ^ j := by
  rw [T.iteratedFDeriv_comp_right hf y le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp
end GlobalTheory.ExpTypeDense
