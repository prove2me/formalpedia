-- Prove2me | solution 1 for GlobalTheory.T.projection_erase_root_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:10.976207+00:00
-- url     : https://prove2.me/submissions/5460ccae-c5d8-4823-a604-4ad071da7bb3

import Mathlib
import Definitions.hex_ab.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormula
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormulaStatement
import Theorems.hex_6a.hex_07.Thm_GlobalTheory_pr_eq_pr_erase_add_rt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : ℕ} {T : Finset (SV k)} {u : SV k}, IsPar T → u ∈ T → ∀ x : A0 k,
  pr T x = pr (T.erase u) x + (⟪rt T u, x⟫_ℝ / ‖rt T u‖ ^ 2) • rt T u := by
  first | exact @GlobalTheory.pr_eq_pr_erase_add_rt | exact GlobalTheory.pr_eq_pr_erase_add_rt | (intros; apply GlobalTheory.pr_eq_pr_erase_add_rt <;> assumption)
end _root_.GlobalTheory.T
