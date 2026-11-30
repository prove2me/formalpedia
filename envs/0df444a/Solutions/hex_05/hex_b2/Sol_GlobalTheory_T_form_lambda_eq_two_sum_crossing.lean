-- Prove2me | solution 1 for GlobalTheory.T.form_lambda_eq_two_sum_crossing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:43.308041+00:00
-- url     : https://prove2.me/submissions/66a43490-4085-4a25-be46-584842e925c8

import Mathlib
import Definitions.hex_49.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossing
import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Theorems.hex_a4.hex_44.Thm_GlobalTheory_FlagCurve_toForm_lamA_eq_two_mul_cross


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ), (toForm (lamA ι N j) : FormPol ι N) = 2 * ∑ s ∈ crSet ι N j, X s := by
  first | exact @GlobalTheory.FlagCurve.toForm_lamA_eq_two_mul_cross | exact GlobalTheory.FlagCurve.toForm_lamA_eq_two_mul_cross | (intros; apply GlobalTheory.FlagCurve.toForm_lamA_eq_two_mul_cross <;> assumption)
end _root_.GlobalTheory.T
