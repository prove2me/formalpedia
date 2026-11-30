-- Prove2me | Definitions.hex_b8.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ConductorLocalPartDvdIff
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ConductorLocalPartDvdIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:43.692444+00:00
-- url     : https://prove2.me/theorems/b823ba61-3ed7-5e54-86a0-caf33ccfec53
-- title:
--   Conductor Local Part Dvd Iff
-- statement:
--   Definitions and structural lemmas for Conductor Local Part Dvd Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ConductorLocalPartDvdIff.lean

import Definitions.hex_77.hex_a0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_LogRootDiscChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
end KStar.Ram


