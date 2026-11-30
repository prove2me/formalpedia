-- Prove2me | Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
-- name    : Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:19:38.922048+00:00
-- url     : https://prove2.me/theorems/b25c55a7-177c-4dc6-895d-b587afc165c3
-- title:
--   Bad Primes
-- statement:
--   Definitions and structural lemmas for Bad Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadPrimes.lean

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)
end Formalism.BasicNotions.Host


