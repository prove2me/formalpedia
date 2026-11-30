-- Prove2me | solution 1 for GlobalTheory.Survey.MatrixExponentialEntries.norm_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:40:28.466337+00:00
-- url     : https://prove2.me/submissions/79a4cf64-a0c8-4c38-873f-a0dd7cd8a3ee

import Mathlib
import Definitions.hex_9b.hex_12.Def_Formalism_PeriodIntegrals_CapelliEig
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.MatrixExponentialEntries
open PI.UpqRep
namespace GlobalTheory.Survey.MatrixExponentialEntries
theorem _root_.solution {ε : Fin 1 → Bool} {g : M₁} (hg : inUJ ε g) : ‖g 0 0‖ = 1 := by
  have h := congrFun (congrFun hg 0) 0
  simp only [Jm, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq] at h
  have h2 := congrArg norm h
  have h3 : ‖(if ε 0 = true then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
  simp only [norm_mul, norm_star, h3] at h2
  nlinarith [norm_nonneg (g 0 0)]
end GlobalTheory.Survey.MatrixExponentialEntries
