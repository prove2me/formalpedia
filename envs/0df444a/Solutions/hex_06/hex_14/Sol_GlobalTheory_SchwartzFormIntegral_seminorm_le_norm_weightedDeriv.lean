-- Prove2me | solution 1 for GlobalTheory.SchwartzFormIntegral.seminorm_le_norm_weightedDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:07.237799+00:00
-- url     : https://prove2.me/submissions/a375ffe6-f7cd-4c11-b5fe-4b2dcbe16bfc

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwartzFormIntegral
open scoped BoundedContinuousFunction
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
namespace GlobalTheory.SchwartzFormIntegral
theorem _root_.solution (m n : ℕ) (φ : SchwartzMap D ℂ) :
    SchwartzMap.seminorm ℂ m n φ ≤ ‖weightedDeriv m n φ‖ :=
  SchwartzMap.seminorm_le_bound ℂ m n φ (norm_nonneg _) (fun x => by
    have := (weightedDeriv m n φ).norm_coe_le_norm x
    rwa [weightedDeriv_apply, norm_smul, Real.norm_of_nonneg (by positivity)] at this)
end GlobalTheory.SchwartzFormIntegral
