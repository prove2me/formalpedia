-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.parseval_bound_of_inner_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:48:14.761273+00:00
-- url     : https://prove2.me/submissions/5baf1548-1add-47f2-b596-6acc81c8f45d

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_71.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParsevalBoundMax
import Definitions.hex_a7.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParsevalBoundOfInnerNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval
theorem _root_.solution (Φ : Sw) (N : ℕ) : ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (h : M22) (v : ℝ),
    (Matrix.of h).det ≠ 0 → h 0 0 * h 0 1 + h 1 0 * h 1 1 ≠ 0 → ‖Ae Φ ε h v‖ ≤ C * Dk N h := by
  obtain ⟨C, hC⟩ := parseval_bound Φ N
  exact ⟨C, fun ε hε hε1 h v hdet _ => hC ε hε hε1 h v hdet⟩
end GlobalTheory.CompanionTheory.Parseval
