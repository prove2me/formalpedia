-- Prove2me | solution 1 for GlobalTheory.ChainSmul.chainTo_update_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:09:16.069539+00:00
-- url     : https://prove2.me/submissions/66bb157c-0ea2-4885-9a3d-cf7dc1a62413

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_4a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearMapChainCompositeUpdateSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FunObj
open GlobalTheory GlobalTheory.ChainSmul
namespace GlobalTheory.ChainSmul
theorem _root_.solution {V : ℕ → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (k : ∀ j, V j →ₗ[ℂ] V (j + 1)) (j₀ : ℕ) (B : V j₀ →ₗ[ℂ] V (j₀ + 1)) :
    ∀ n, n ≤ j₀ → chainTo (Function.update k j₀ B) n = chainTo k n
  | 0, _ => rfl
  | n + 1, h => by
    have hne : n ≠ j₀ := by omega
    show Function.update k j₀ B n ∘ₗ chainTo (Function.update k j₀ B) n = k n ∘ₗ chainTo k n
    rw [Function.update_of_ne hne, solution k j₀ B n (by omega)]
end GlobalTheory.ChainSmul
