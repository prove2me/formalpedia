-- Prove2me | Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:24:58.595045+00:00
-- url     : https://prove2.me/theorems/7048f2af-6725-5f83-81a1-06fc604987ca
-- title:
--   Decomp
-- statement:
--   Definitions and structural lemmas for Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/Decomp.lean

import Definitions.hex_de.hex_e0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_IsImagQuad
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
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


