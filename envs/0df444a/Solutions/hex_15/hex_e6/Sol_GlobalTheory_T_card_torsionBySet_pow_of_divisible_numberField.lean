-- Prove2me | solution 1 for GlobalTheory.T.card_torsionBySet_pow_of_divisible_numberField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:21:51.346297+00:00
-- url     : https://prove2.me/submissions/e2e59fa4-ce70-4f6c-a8c7-a751ad5a4a5d

import Mathlib
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberField
import Mathlib
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Theorems.hex_fd.hex_84.Thm_GlobalTheory_torsion_pow_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (M : Type) [AddCommGroup M] [Module (𝓞 F) M] (w0 : Ideal (𝓞 F)) (h : ℕ), w0.IsMaximal → w0 ≠ ⊥ → (∀ c : 𝓞 F, c ≠ 0 → Function.Surjective (fun g : M => c • g)) → Nat.card (Submodule.torsionBySet (𝓞 F) M (w0 : Set (𝓞 F))) = Nat.card (𝓞 F ⧸ w0) ^ h → ∀ j : ℕ, Nat.card (Submodule.torsionBySet (𝓞 F) M ((w0 ^ j : Ideal (𝓞 F)) : Set (𝓞 F))) = Nat.card (𝓞 F ⧸ w0) ^ (j * h) := by
  first | (exact @GlobalTheory.torsion_pow_card) | (exact GlobalTheory.torsion_pow_card) | (intros; apply GlobalTheory.torsion_pow_card  <;> assumption)
end _root_.GlobalTheory.T
