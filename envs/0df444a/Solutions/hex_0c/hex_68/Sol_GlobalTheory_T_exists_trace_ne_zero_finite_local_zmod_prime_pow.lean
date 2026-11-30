-- Prove2me | solution 1 for GlobalTheory.T.exists_trace_ne_zero_finite_local_zmod_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:36:02.633101+00:00
-- url     : https://prove2.me/submissions/203882fa-09bf-46fb-a130-f725fec9783a

import Mathlib
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTraceNeZeroFiniteLocalZmodPrimePow
import Mathlib
import Definitions.hex_96.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTraceNeZeroFiniteLocalZmodPrimePowStatement
import Theorems.hex_7f.hex_c7.Thm_GlobalTheory_LocalTraceNonzero_exists_trace_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l b e : ℕ) [Fact l.Prime] (B : Type) [CommRing B] [Finite B] [Algebra (ZMod (l ^ b)) B] (π : B), 0 < e → (∀ x : B, ¬ IsUnit x ↔ π ∣ x) → Ideal.span {((l : ℕ) : B)} = Ideal.span {π ^ e} → Nat.card B = Nat.card (B ⧸ Ideal.span {π}) ^ (b * e) → ¬ l ^ b ∣ e → ∃ c : B, Algebra.trace (ZMod (l ^ b)) B c ≠ 0 := by
  first | exact @GlobalTheory.LocalTraceNonzero.exists_trace_ne_zero | exact GlobalTheory.LocalTraceNonzero.exists_trace_ne_zero | (intros; apply GlobalTheory.LocalTraceNonzero.exists_trace_ne_zero <;> assumption)
end _root_.GlobalTheory.T
