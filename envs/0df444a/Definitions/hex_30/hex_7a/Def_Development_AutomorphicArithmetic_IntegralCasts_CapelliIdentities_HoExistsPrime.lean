-- Prove2me | Definitions.hex_30.hex_7a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HoExistsPrime
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HoExistsPrime
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:39:48.615477+00:00
-- url     : https://prove2.me/theorems/307ab65c-7ba0-47e7-9721-6eaba79c6d09
-- title:
--   Ho Exists Prime
-- statement:
--   Definitions and structural lemmas for Ho Exists Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HoExistsPrime.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qj17.Pl :
    Type :=
    IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)


