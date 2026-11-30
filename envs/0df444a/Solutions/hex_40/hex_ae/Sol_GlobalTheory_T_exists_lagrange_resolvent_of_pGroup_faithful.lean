-- Prove2me | solution 1 for GlobalTheory.T.exists_lagrange_resolvent_of_pGroup_faithful
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:50:53.348135+00:00
-- url     : https://prove2.me/submissions/4dfdea0e-8879-4bd9-b456-040deabfc4ff

import Mathlib
import Definitions.hex_9f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLagrangeResolventOfPGroupFaithful
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_eb.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLagrangeResolventOfPGroupFaithfulStatement
import Theorems.hex_9e.hex_97.Thm_GlobalTheory_AlmostEt_exists_lagrange_resolvent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [MulSemiringAction G L] [Finite G] [Nontrivial G] [FaithfulSMul G L], IsPGroup p G → ∀ ζ : L, IsPrimitiveRoot ζ p → (∀ g : G, g • ζ = ζ) → ∃ (σ : G) (α : L), α ≠ 0 ∧ σ • α = ζ * α ∧ ∀ g : G, g • α ^ p = α ^ p := by
  first | exact @GlobalTheory.AlmostEt.exists_lagrange_resolvent | exact GlobalTheory.AlmostEt.exists_lagrange_resolvent | (intros; apply GlobalTheory.AlmostEt.exists_lagrange_resolvent <;> assumption)
end _root_.GlobalTheory.T
