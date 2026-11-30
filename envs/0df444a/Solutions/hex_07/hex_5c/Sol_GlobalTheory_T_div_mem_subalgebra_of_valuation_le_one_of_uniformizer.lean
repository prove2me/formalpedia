-- Prove2me | solution 1 for GlobalTheory.T.div_mem_subalgebra_of_valuation_le_one_of_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:22:39.687747+00:00
-- url     : https://prove2.me/submissions/15537c2a-6e45-408c-bfda-1c13c4b2facd

import Mathlib
import Definitions.hex_1e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivMemSubalgebraOfValuationLeOneOfUniformizer
import Mathlib
import Definitions.hex_47.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivMemSubalgebraOfValuationLeOneOfUniformizerStatement
import Theorems.hex_fe.hex_9f.Thm_GlobalTheory_K5_IntFrac_mem_of_div_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O Ω : Type) [CommRing O] [Field Ω] [Algebra O Ω] (v : Valuation Ω NNReal), (∀ x : Ω, v x ≤ 1 ↔ IsIntegral O x) →
  ∀ (B : Subalgebra O Ω), (∀ x ∈ B, v x ≤ 1) → ∀ π ∈ B, π ≠ 0 → v π < 1 → (∀ x ∈ B, v x < 1 → x / π ∈ B) →
  ∀ a ∈ B, ∀ b ∈ B, v (a / b) ≤ 1 → a / b ∈ B := by
  first | exact @GlobalTheory.K5.IntFrac.mem_of_div_le_one | exact GlobalTheory.K5.IntFrac.mem_of_div_le_one | (intros; apply GlobalTheory.K5.IntFrac.mem_of_div_le_one <;> assumption)
end _root_.GlobalTheory.T
