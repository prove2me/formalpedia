-- Prove2me | solution 1 for GlobalTheory.T.away_quotient_span_eq_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:26.628965+00:00
-- url     : https://prove2.me/submissions/edc3c794-3dc3-4623-a0be-a35828b85689

import Mathlib
import Definitions.hex_2a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayQuotientEqLocalization
import Mathlib
import Definitions.hex_f8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAwayQuotientEqLocalizationStatement
import Theorems.hex_e4.hex_16.Thm_GlobalTheory_etale_away_quotient_eq_localization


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
theorem _root_.solution : ∀ (B D : Type) [CommRing B] [IsDedekindDomain B] [CommRing D] [Algebra B D] [Algebra.Etale B D] (f : B), f ≠ 0 → ∀ (P : Ideal B), P.IsMaximal → f ∈ P → ∀ (Q : Ideal D), Q.IsPrime → Q.comap (algebraMap B D) = P → (∀ d : D, ∃ b : B, d - algebraMap B D b ∈ Q) → ∃ g : D, (∀ a : Localization.Away g, ∃ b : B, a - algebraMap B (Localization.Away g) b ∈ Ideal.span {algebraMap B (Localization.Away g) f}) ∧ ∀ b : B, algebraMap B (Localization.Away g) b ∈ Ideal.span {algebraMap B (Localization.Away g) f} ↔ ∃ s : B, s ∉ P ∧ s * b ∈ Ideal.span {f} := by
  first | (exact @GlobalTheory.etale_away_quotient_eq_localization) | (exact GlobalTheory.etale_away_quotient_eq_localization) | (intros; apply GlobalTheory.etale_away_quotient_eq_localization  <;> assumption)
end _root_.GlobalTheory.T
