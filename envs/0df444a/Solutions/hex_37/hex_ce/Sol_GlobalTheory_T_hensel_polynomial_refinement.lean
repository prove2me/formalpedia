-- Prove2me | solution 1 for GlobalTheory.T.hensel_polynomial_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:57:06.969055+00:00
-- url     : https://prove2.me/submissions/6c40071e-4e6a-4dba-97f3-31fc915ae5d3

import Mathlib
import Definitions.hex_70.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HenselPolynomialRefinement
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_1e.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HenselPolynomialRefinementStatement
import Theorems.hex_02.hex_50.Thm_GlobalTheory_CompanionTheory_AicStep_aic_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Type) [CommRing B] (T : Type) [CommRing T] (π : B) (g : B →+* T), IsCompl π g → π ∈ nonZeroDivisors B → AIC B → VAL π → ∀ P : Polynomial T, P.Monic → 0 < P.natDegree → ∀ (M : ℕ) (a : B), P.eval (g a) ∈ Ideal.span {g π ^ (P.natDegree * M)} → ∃ a₁ : B, a₁ - a ∈ Ideal.span {π ^ M} ∧ P.eval (g a₁) ∈ Ideal.span {g π ^ (P.natDegree * (M + 1))} := by
  first | exact @GlobalTheory.CompanionTheory.AicStep.aic_step | exact GlobalTheory.CompanionTheory.AicStep.aic_step | (intros; apply GlobalTheory.CompanionTheory.AicStep.aic_step <;> assumption)
end _root_.GlobalTheory.T
