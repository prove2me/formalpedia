-- Prove2me | solution 1 for GlobalTheory.T.ramificationJumpSum_eq_sum_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:54:30.935482+00:00
-- url     : https://prove2.me/submissions/ce450175-6258-4fbe-bd8b-19a0b65e4548

import Mathlib
import Definitions.hex_d3.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumEqSumRange
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumEqSumRangeStatement
import Theorems.hex_a8.hex_b7.Thm_GlobalTheory_PMon_Ram_jumpSum_eq_sum_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] (R : ℕ → Subgroup G) (A B : Subgroup G) (n : ℕ), Antitone R → (∀ t, t < n ↔ ¬ A ⊓ R t ≤ B) → jumpSum R A B = ∑ t ∈ Finset.range n, Nat.card ↥(A ⊓ R t) := by
  first | exact @GlobalTheory.PMon.Ram.jumpSum_eq_sum_range | exact GlobalTheory.PMon.Ram.jumpSum_eq_sum_range | (intros; apply GlobalTheory.PMon.Ram.jumpSum_eq_sum_range <;> assumption)
end _root_.GlobalTheory.T
