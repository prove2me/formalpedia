-- Prove2me | Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
-- name    : Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:05:14.294209+00:00
-- url     : https://prove2.me/theorems/6f639b1d-3d86-46d1-9d5d-ba7ddccd14e1
-- title:
--   Int Cast Dvd Of Dvd Integers
-- statement:
--   Definitions and structural lemmas for Int Cast Dvd Of Dvd Integers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/IntCastDvdOfDvdIntegers.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions
open NumberField
namespace D7
variable (D : D7)
def modT : ℕ := D.host.QS * D.host.q * D.host.d * (D.host.g 0 * D.host.g 1) ^ 2
end D7
end Formalism.BasicNotions
end


