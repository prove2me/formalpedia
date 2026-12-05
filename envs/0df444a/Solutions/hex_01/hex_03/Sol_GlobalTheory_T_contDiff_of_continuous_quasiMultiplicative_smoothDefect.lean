-- Prove2me | solution 1 for GlobalTheory.T.contDiff_of_continuous_quasiMultiplicative_smoothDefect
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:26:09.128483+00:00
-- url     : https://prove2.me/submissions/7cd61338-2dd5-49a9-80be-3a9fe25ea443

import Mathlib
import Definitions.hex_a7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffOfContinuousQuasiMultiplicativeSmoothDef
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_9e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffOfContinuousQuasiMultiplicativeSmoothDefStatement
import Theorems.hex_c3.hex_e4.Thm_GlobalTheory_FuncEqSmooth_contDiff_of_func_eq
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
theorem solution : ∀ (c : ℝ → ℂ) (E : ℝ → ℝ → ℂ) (U : Set (ℝ × ℝ)), Continuous c → c 0 ≠ 0 → IsOpen U → (∀ s, (s, 0) ∈ U) →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => E p.1 p.2) U → (∀ p ∈ U, c (p.1 + p.2) = c p.1 * c p.2 * E p.1 p.2) →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c := by
  first | exact @GlobalTheory.FuncEqSmooth.contDiff_of_func_eq | exact GlobalTheory.FuncEqSmooth.contDiff_of_func_eq | (intros; apply GlobalTheory.FuncEqSmooth.contDiff_of_func_eq <;> assumption)
