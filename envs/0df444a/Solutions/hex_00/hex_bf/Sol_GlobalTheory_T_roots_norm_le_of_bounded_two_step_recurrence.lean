-- Prove2me | solution 1 for GlobalTheory.T.roots_norm_le_of_bounded_two_step_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:15:23.824673+00:00
-- url     : https://prove2.me/submissions/ed63bda1-f71e-436f-840a-c53f2b97a1f2

import Mathlib
import Definitions.hex_40.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootsNormLeOfBoundedTwoStepRecurrence
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_8e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootsNormLeOfBoundedTwoStepRecurrenceStatement
import Theorems.hex_cc.hex_f9.Thm_GlobalTheory_roots_norm_le_of_bounded_two_step_recursion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (x y : ℂ) (c : ℕ → ℂ) (C R : ℝ), 0 ≤ R → c 0 = 1 → c 1 = x + y → (∀ r, c (r + 2) = (x + y) * c (r + 1) - x * y * c r) → (∀ r, ‖c r‖ ≤ C * R ^ r) → ‖x‖ ≤ R ∧ ‖y‖ ≤ R := by
  first | exact @GlobalTheory.roots_norm_le_of_bounded_two_step_recursion | exact GlobalTheory.roots_norm_le_of_bounded_two_step_recursion | (intros; apply GlobalTheory.roots_norm_le_of_bounded_two_step_recursion <;> assumption)
end _root_.GlobalTheory.T
