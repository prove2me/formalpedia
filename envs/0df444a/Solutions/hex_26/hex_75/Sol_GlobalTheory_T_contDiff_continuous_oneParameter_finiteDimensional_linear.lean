-- Prove2me | solution 1 for GlobalTheory.T.contDiff_continuous_oneParameter_finiteDimensional_linear
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:02:36.601944+00:00
-- url     : https://prove2.me/submissions/25f76f35-1e46-428a-b043-f026752f1929

import Mathlib
import Definitions.hex_14.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffContinuousOneParameterFiniteDimensionalL
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_4c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffContinuousOneParameterFiniteDimensionalLStatement
import Theorems.hex_a8.hex_a3.Thm_GlobalTheory_contDiff_toCLM_of_continuous_oneParameter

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
theorem solution : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (A : ℝ → W →ₗ[ℝ] W),
    (∀ w, Continuous fun t => A t w) → (∀ s t, A (s + t) = (A s).comp (A t)) → A 0 = LinearMap.id →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => LinearMap.toContinuousLinearMap (A t)) := by
  first | exact @GlobalTheory.contDiff_toCLM_of_continuous_oneParameter | exact GlobalTheory.contDiff_toCLM_of_continuous_oneParameter | (intros; apply GlobalTheory.contDiff_toCLM_of_continuous_oneParameter <;> assumption)
