-- Prove2me | solution 1 for GlobalTheory.T.schwartz_double_integral_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:32.529566+00:00
-- url     : https://prove2.me/submissions/f55075c0-d049-4c3e-966e-ec290235d4b9

import Mathlib
import Definitions.hex_d0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDoubleIntegralExists
import Mathlib
import Definitions.hex_41.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDoubleIntegralExistsStatement
import Theorems.hex_4d.hex_92.Thm_GlobalTheory_schwartz_iterated_integral_of_dominated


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
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μα : Measure α) (μβ : Measure β) (Fm : α → β → SchwartzMap V ℂ),
    (∀ (m : ℕ) (t : V) (k : α), AEStronglyMeasurable (fun l => iteratedFDeriv ℝ m (Fm k l) t) μβ) →
    (∀ (m : ℕ) (t : V), AEStronglyMeasurable (fun k => ∫ l, iteratedFDeriv ℝ m (Fm k l) t ∂μβ) μα) →
    (∀ n m : ℕ, ∃ Bd : α → β → ℝ, (∀ k, Integrable (Bd k) μβ) ∧ Integrable (fun k => ∫ l, Bd k l ∂μβ) μα ∧
      ∀ k l t, ‖t‖ ^ n * ‖iteratedFDeriv ℝ m (Fm k l) t‖ ≤ Bd k l) →
    ∃ g : SchwartzMap V ℂ, ∀ t, g t = ∫ k, ∫ l, Fm k l t ∂μβ ∂μα := by
  first | exact @GlobalTheory.schwartz_iterated_integral_of_dominated | exact GlobalTheory.schwartz_iterated_integral_of_dominated | (intros; apply GlobalTheory.schwartz_iterated_integral_of_dominated <;> assumption)
end _root_.GlobalTheory.T
