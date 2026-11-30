-- Prove2me | Definitions.hex_4e.hex_79.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalRoots
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalRoots
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:53:17.000139+00:00
-- url     : https://prove2.me/theorems/4e799450-ce6b-4b60-8209-f201d31335ff
-- title:
--   Gal Roots
-- statement:
--   Definitions and structural lemmas for Gal Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/TotallyRealRoots/GalRoots.lean

import Definitions.hex_c5.hex_e4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalDefs
import Definitions.hex_51.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_PrincTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E]
end KStar.TotallyRealRoots


