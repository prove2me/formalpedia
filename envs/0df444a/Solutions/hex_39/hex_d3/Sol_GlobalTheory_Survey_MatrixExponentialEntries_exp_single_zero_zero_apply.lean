-- Prove2me | solution 1 for GlobalTheory.Survey.MatrixExponentialEntries.exp_single_zero_zero_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:30:08.761305+00:00
-- url     : https://prove2.me/submissions/e248048a-6f92-47ff-9ea2-d69275966c1c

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
theorem _root_.solution (z : ℂ) : (NormedSpace.exp (z • (Matrix.single 0 0 1 : M₁))) 0 0 = Complex.exp z := by
  have : z • (Matrix.single 0 0 1 : M₁) = Matrix.diagonal (fun _ => z) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [this, Matrix.exp_diagonal]
  simp [Pi.exp_def, Complex.exp_eq_exp_ℂ]
end GlobalTheory.Survey.MatrixExponentialEntries
