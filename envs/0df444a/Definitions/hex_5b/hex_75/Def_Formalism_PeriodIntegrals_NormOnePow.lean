-- Prove2me | Definitions.hex_5b.hex_75.Def_Formalism_PeriodIntegrals_NormOnePow
-- name    : Formalism_PeriodIntegrals_NormOnePow
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:22:45.085995+00:00
-- url     : https://prove2.me/theorems/5b759a5f-7f19-45a0-b042-d59b2a618fa4
-- title:
--   Norm One Pow
-- statement:
--   Definitions and structural lemmas for Norm One Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/NormOnePow.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace PI
def NormOnePow : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (c : E →+* E), (∀ x, c (c x) = x) →
    ∀ 𝔞 𝔟 : Submodule (𝓞 E) E, (∀ x, x ∈ 𝔟 ↔ c x ∈ 𝔞) → 𝔞 * 𝔟 = 1 →
      ∃ (h : ℕ) (z : E), 0 < h ∧ z * c z = 1 ∧ 𝔞 ^ h = Submodule.span (𝓞 E) {z}
end PI


