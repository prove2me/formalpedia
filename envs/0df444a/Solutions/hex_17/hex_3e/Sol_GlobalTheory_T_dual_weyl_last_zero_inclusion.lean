-- Prove2me | solution 1 for GlobalTheory.T.dual_weyl_last_zero_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:57:14.205263+00:00
-- url     : https://prove2.me/submissions/83b9a27e-7d27-4145-ac18-b9235f55d1b4

import Mathlib
import Definitions.hex_96.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusion
import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLastZeroInclusionStatement
import Theorems.hex_c8.hex_7a.Thm_GlobalTheory_BrCompare_exists_eq_incl_of_last_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (ν : Fin (n + 1) → ℕ), ν (Fin.last n) = 0 → ∀ x ∈ dualWeyl K (n + 1) (n + 1) ν, ∃ x' ∈ dualWeyl K (n + 1) n (fun i => ν i.castSucc), x = incl K n x' := by
  first | exact @GlobalTheory.BrCompare.exists_eq_incl_of_last_eq_zero | exact GlobalTheory.BrCompare.exists_eq_incl_of_last_eq_zero | (intros; apply GlobalTheory.BrCompare.exists_eq_incl_of_last_eq_zero <;> assumption)
end _root_.GlobalTheory.T
