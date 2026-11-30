-- Prove2me | Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogDenominatorBoundPrimes
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogDenominatorBoundPrimes
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:03:32.93891+00:00
-- url     : https://prove2.me/theorems/2a6e0183-35be-510c-abc1-1ed4bd22fc0c
-- title:
--   Log Denominator Bound Primes
-- statement:
--   Definitions and structural lemmas for Log Denominator Bound Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogDenominatorBoundPrimes.lean

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.ClearConstants
def expo (q p : ℕ) : ℕ := if p = 2 then 2 * q else q / (p - 1)
end GlobalTheory.CompanionTheory.Ar.ClearConstants


