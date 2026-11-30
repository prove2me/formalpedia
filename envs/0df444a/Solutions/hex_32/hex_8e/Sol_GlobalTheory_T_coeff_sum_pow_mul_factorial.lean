-- Prove2me | solution 1 for GlobalTheory.T.coeff_sum_pow_mul_factorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:01:25.058181+00:00
-- url     : https://prove2.me/submissions/1634b383-3cd5-4093-baf6-802f18768b19

import Mathlib
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorial
import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Theorems.hex_ef.hex_d8.Thm_GlobalTheory_MultinomCoeff_coeff_mono_sum_pow_mul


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
theorem _root_.solution : ∀ {σ : Type} [DecidableEq σ] (C R : Finset σ) (k : ℕ) (ω : MvPolynomial σ ℝ), coeff (mono R) ((∑ s ∈ C, X s) ^ k * ω) = (k.factorial : ℝ) * ∑ U ∈ (R ∩ C).powersetCard k, coeff (mono (R \ U)) ω := by
  first | exact @GlobalTheory.MultinomCoeff.coeff_mono_sum_pow_mul | exact GlobalTheory.MultinomCoeff.coeff_mono_sum_pow_mul | (intros; apply GlobalTheory.MultinomCoeff.coeff_mono_sum_pow_mul <;> assumption)
end _root_.GlobalTheory.T
