-- Prove2me | Definitions.hex_6c.hex_ad.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Plc
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Plc
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:26.934804+00:00
-- url     : https://prove2.me/theorems/6cad00fd-2d9d-4603-9f26-bb1578cbbc2b
-- title:
--   Plc
-- statement:
--   Definitions and structural lemmas for Plc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/Plc.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qe49.Plc :
    (E : Type) → [Field E] → Type :=
    fun (E : Type) [Field E] ↦ IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)


