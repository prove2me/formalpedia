-- Prove2me | Definitions.hex_e8.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisBis
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisBis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:30:07.570853+00:00
-- url     : https://prove2.me/theorems/e828240e-cc71-510c-a581-a09b4620f7bd
-- title:
--   Imports Bis Bis
-- statement:
--   Definitions and structural lemmas for Imports Bis Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsBisBis.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.DYhc9.IsLat :
    {E : Type} → [inst : Field E] → {N : ℕ} → Submodule (NumberField.RingOfIntegers E) (Fin N → E) → Prop :=
    fun {E : Type} [Field E] {N : ℕ} (Λ : Submodule (NumberField.RingOfIntegers E) (Fin N → E)) ↦
      Λ.FG ∧ Submodule.span E (↑Λ : Set (Fin N → E)) = ⊤


