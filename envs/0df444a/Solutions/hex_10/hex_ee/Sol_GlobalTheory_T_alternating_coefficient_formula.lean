-- Prove2me | solution 1 for GlobalTheory.T.alternating_coefficient_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:09:05.001403+00:00
-- url     : https://prove2.me/submissions/1be96a49-41cd-41d8-be7d-41c6bd931bda

import Mathlib
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Theorems.hex_1b.hex_53.Thm_GlobalTheory_AltCoeffPow_altCoeff_X_pow_mul_linRoot_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (n : ι → Fin N → ℕ) (u : ι → Fin N → ℝ) (τ' : ι) (i : Fin N) (m M : ℕ), M + m = ∑ τ, ∑ c, n τ c → altCoeff n (X (τ', i) ^ m * linRoot u ^ M) = (-1) ^ (dimFl ι N + M) * (M.factorial : ℝ) * (eval (u τ') ((pderiv i)^[m] (detE (n τ'))) * ∏ τ ∈ univ.erase τ', eval (u τ) (detE (n τ))) := by
  first | exact @GlobalTheory.AltCoeffPow.altCoeff_X_pow_mul_linRoot_pow | exact GlobalTheory.AltCoeffPow.altCoeff_X_pow_mul_linRoot_pow | (intros; apply GlobalTheory.AltCoeffPow.altCoeff_X_pow_mul_linRoot_pow <;> assumption)
end _root_.GlobalTheory.T
