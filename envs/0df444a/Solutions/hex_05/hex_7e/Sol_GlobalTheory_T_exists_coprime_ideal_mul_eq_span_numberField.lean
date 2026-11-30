-- Prove2me | solution 1 for GlobalTheory.T.exists_coprime_ideal_mul_eq_span_numberField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:23:35.917423+00:00
-- url     : https://prove2.me/submissions/a23f4ea3-a03a-421d-8843-6fbe917c5c9e

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeIdealMulEqSpanNumberField
import Mathlib
import Definitions.hex_7f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeIdealMulEqSpanNumberFieldStatement
import Theorems.hex_07.hex_87.Thm_GlobalTheory_IdealPrincipalCoprime_exists_mul_eq_span_coprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (p : ℕ), p.Prime → ∀ (w : Ideal (𝓞 F)), w ≠ ⊥ → ∃ (g e : 𝓞 F) (𝔟 : Ideal (𝓞 F)), g ≠ 0 ∧ e ∈ w ∧ 1 - e ∈ 𝔟 ∧ w * 𝔟 = Ideal.span {g} ∧ 𝔟 ⊔ Ideal.span {(p : 𝓞 F)} = ⊤ := by
  first | (exact @GlobalTheory.IdealPrincipalCoprime.exists_mul_eq_span_coprime) | (exact GlobalTheory.IdealPrincipalCoprime.exists_mul_eq_span_coprime) | (intros; apply GlobalTheory.IdealPrincipalCoprime.exists_mul_eq_span_coprime  <;> assumption)
end _root_.GlobalTheory.T
