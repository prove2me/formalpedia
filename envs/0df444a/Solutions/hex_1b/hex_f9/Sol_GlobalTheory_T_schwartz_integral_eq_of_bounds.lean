-- Prove2me | solution 1 for GlobalTheory.T.schwartz_integral_eq_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:42.105992+00:00
-- url     : https://prove2.me/submissions/66201edd-77ea-4968-8cf7-1e773b858e15

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds
import Mathlib
import Definitions.hex_8d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBoundsStatement
import Theorems.hex_77.hex_f3.Thm_GlobalTheory_SchwartzFormIntegral_form_integral_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D S : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (ν : Measure S) (f : S → SchwartzMap D ℂ) (F : SchwartzMap D ℂ),
    Continuous f →
    (∀ m n : ℕ, ∃ c : S → ℝ, Integrable c ν ∧ ∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) →
    (∀ (n : ℕ) (x : D), iteratedFDeriv ℝ n F x = ∫ s, iteratedFDeriv ℝ n (f s) x ∂ν) →
    ∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, T F = ∫ s, T (f s) ∂ν := by
  first | exact @GlobalTheory.SchwartzFormIntegral.form_integral_comm | exact GlobalTheory.SchwartzFormIntegral.form_integral_comm | (intros; apply GlobalTheory.SchwartzFormIntegral.form_integral_comm <;> assumption)
end _root_.GlobalTheory.T
