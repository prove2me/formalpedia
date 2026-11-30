-- Prove2me | solution 1 for GlobalTheory.T.vandermonde_derivative_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:13.040313+00:00
-- url     : https://prove2.me/submissions/e38dfa01-fff4-4240-9808-68da14277df7

import Mathlib
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_96.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBoundStatement
import Theorems.hex_db.hex_c2.Thm_GlobalTheory_FlagHook_abs_iterate_pderiv_detE_rho_div_le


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
theorem _root_.solution : ∀ (N n : ℕ) (v : Fin N → ℝ) (i : Fin N) (g : ℝ), 0 < g → (∀ a b, a ≠ b → v a ≠ v b) → (∀ a, a ≠ i → g ≤ |v i - v a|) → |eval v ((pderiv i)^[n] (detE (rho N))) / eval v (detE (rho N))| ≤ ((N : ℝ) / g) ^ n := by
  first | exact @GlobalTheory.FlagHook.abs_iterate_pderiv_detE_rho_div_le | exact GlobalTheory.FlagHook.abs_iterate_pderiv_detE_rho_div_le | (intros; apply GlobalTheory.FlagHook.abs_iterate_pderiv_detE_rho_div_le <;> assumption)
end _root_.GlobalTheory.T
