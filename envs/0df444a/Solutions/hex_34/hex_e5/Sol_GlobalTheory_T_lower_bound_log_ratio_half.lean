-- Prove2me | solution 1 for GlobalTheory.T.lower_bound_log_ratio_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:57:07.341489+00:00
-- url     : https://prove2.me/submissions/4213c012-d7c0-44a3-8893-003e938f08e9

import Mathlib
import Definitions.hex_93.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioHalf
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundLogRatioHalfStatement
import Theorems.hex_9a.hex_a1.Thm_GlobalTheory_neg_mul_log_div_sq_le_of_linear_sub_log_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ C : ℝ, ∃ C' : ℝ, ∀ B t x h : ℝ, 2 ≤ B → 0 < t → t ≤ 1 / 2 → 0 ≤ x → t / 4 * x - C * Real.log (2 + x) - C * Real.log B - C ≤ h → -(C' * Real.log (B / t ^ 2)) ≤ h := by
  first | exact @GlobalTheory.neg_mul_log_div_sq_le_of_linear_sub_log_le | exact GlobalTheory.neg_mul_log_div_sq_le_of_linear_sub_log_le | (intros; apply GlobalTheory.neg_mul_log_div_sq_le_of_linear_sub_log_le <;> assumption)
end _root_.GlobalTheory.T
