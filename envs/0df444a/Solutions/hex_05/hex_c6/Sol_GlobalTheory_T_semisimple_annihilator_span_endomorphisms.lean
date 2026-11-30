-- Prove2me | solution 1 for GlobalTheory.T.semisimple_annihilator_span_endomorphisms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:39:09.587639+00:00
-- url     : https://prove2.me/submissions/c2f69c59-2af6-45eb-9cb4-7933b88f73ca

import Mathlib
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleAnnihilatorSpanEndomorphisms
import Mathlib
import Definitions.hex_02.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleAnnihilatorSpanEndomorphismsStatement
import Theorems.hex_e9.hex_e9.Thm_GlobalTheory_semisimple_mem_sum_endo_images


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
theorem _root_.solution : ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M], IsSemisimpleModule R M → ∀ (n : ℕ) (w : Fin n → M) (v : M), (∀ a : R, (∀ j, a • w j = 0) → a • v = 0) → ∃ f : Fin n → (M →ₗ[R] M), v = ∑ j, f j (w j) := by
  first | exact @GlobalTheory.semisimple_mem_sum_endo_images | exact GlobalTheory.semisimple_mem_sum_endo_images | (intros; apply GlobalTheory.semisimple_mem_sum_endo_images <;> assumption)
end _root_.GlobalTheory.T
