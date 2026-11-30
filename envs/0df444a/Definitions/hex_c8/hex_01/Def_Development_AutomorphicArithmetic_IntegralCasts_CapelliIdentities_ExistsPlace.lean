-- Prove2me | Definitions.hex_c8.hex_01.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPlace
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPlace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:21.368074+00:00
-- url     : https://prove2.me/theorems/c801fa13-d654-415a-ba16-2cedfccf8dc4
-- title:
--   Exists Place
-- statement:
--   Definitions and structural lemmas for Exists Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsPlace.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.ExistsPlace.Plc :
    (E : Type) → [Field E] → Type :=
    fun (E : Type) [Field E] ↦ IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)


