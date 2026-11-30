-- Prove2me | solution 1 for GlobalTheory.T.polynomial_lipschitz_coefficient_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:17:40.16749+00:00
-- url     : https://prove2.me/submissions/560616ae-6c3c-4421-9756-1215c35b7c39

import Mathlib
import Definitions.hex_92.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBound
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBoundStatement
import Theorems.hex_af.hex_57.Thm_GlobalTheory_exists_lipschitz_eval_of_coeff_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ), ∃ n : ℝ, 0 ≤ n ∧ ∀ (P : MvPolynomial σ ℝ) (c : ℝ) (a b : σ → ℝ), P.totalDegree ≤ d → (∀ m, |P.coeff m| ≤ c) → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |eval a P - eval b P| ≤ n * c * ‖a - b‖ := by
  first | exact @GlobalTheory.exists_lipschitz_eval_of_coeff_le | exact GlobalTheory.exists_lipschitz_eval_of_coeff_le | (intros; apply GlobalTheory.exists_lipschitz_eval_of_coeff_le <;> assumption)
end _root_.GlobalTheory.T
