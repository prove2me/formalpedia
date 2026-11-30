-- Prove2me | Definitions.hex_9b.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Conjugation
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Conjugation
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:14.24642+00:00
-- url     : https://prove2.me/theorems/9bf179fc-ff32-5ba1-9ee1-e96b5720e76e
-- title:
--   Conjugation
-- statement:
--   Definitions and structural lemmas for Conjugation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Conjugation.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.CMConjugationOfSqrtNeg.conjE :
    (E : Type) → [inst : Field E] → [inst_1 : NumberField E] → [NumberField.IsCMField E] → E ≃+* E :=
    fun (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] ↦ (NumberField.IsCMField.complexConj E).toRingEquiv


