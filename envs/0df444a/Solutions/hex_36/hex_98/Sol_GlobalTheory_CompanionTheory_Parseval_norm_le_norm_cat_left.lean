-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.norm_le_norm_cat_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:58.539122+00:00
-- url     : https://prove2.me/submissions/f51d12ee-6011-43e7-9bde-53ac0a0ba681

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormCatRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval
theorem _root_.solution (A : Ad3.LR.M22) (y : Fin 2 → ℝ) : ‖A‖ ≤ ‖cat A y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun r => ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_
  have h1 : ‖(cat A y) r‖ ≤ ‖cat A y‖ := norm_le_pi_norm (cat A y) r
  refine le_trans ?_ h1
  fin_cases c
  · exact norm_le_pi_norm (cat A y r) 0
  · exact norm_le_pi_norm (cat A y r) 1
end GlobalTheory.CompanionTheory.Parseval
