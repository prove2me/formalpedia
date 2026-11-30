-- Prove2me | solution 1 for GlobalTheory.T.test_class_self_intersection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:50.662684+00:00
-- url     : https://prove2.me/submissions/2b8168fc-2538-463e-b31f-e9090021bedc

import Mathlib
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersection
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_a0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersectionStatement
import Theorems.hex_85.hex_1a.Thm_GlobalTheory_RestTest_restTerm_testClass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), Propor Y → let Q : D.what₂.Tau → ℕ → Pol D.what₂.Tau Y.N := fun _ k => if k = 2 then curveCl D.what₂.Tau Y.N Y.j else 0; Cof Y Q ∧ comb Y Q = testF Y ∧ testI Y < 0 ∧ shAll Y (testF Y) = 2 * testI Y ∧ totAll Y (testF Y) = 0 ∧ ∀ p : ℕ, 2 ≤ p → restTerm Y p Q = 2 * testI Y * Y.vol * (Real.log p / ((p : ℝ) ^ 2 - 1)) := by
  first | exact @GlobalTheory.RestTest.restTerm_testClass | exact GlobalTheory.RestTest.restTerm_testClass | (intros; apply GlobalTheory.RestTest.restTerm_testClass <;> assumption)
end _root_.GlobalTheory.T
