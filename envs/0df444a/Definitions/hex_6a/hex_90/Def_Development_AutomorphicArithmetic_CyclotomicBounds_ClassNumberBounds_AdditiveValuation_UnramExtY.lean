-- Prove2me | Definitions.hex_6a.hex_90.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_AdditiveValuation_UnramExtY
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_AdditiveValuation_UnramExtY
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:34:07.112739+00:00
-- url     : https://prove2.me/theorems/6a906ed3-19a8-4b4d-8b91-91c427eae896
-- title:
--   Unram Ext Y
-- statement:
--   Definitions and structural lemmas for Unram Ext Y, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/AdditiveValuation/UnramExtY.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Binom
open IsLocalRing Polynomial
universe u
variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
end KStar.Binom


