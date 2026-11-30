-- Prove2me | Definitions.hex_47.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_GdotSelf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_GdotSelf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:32:52.191136+00:00
-- url     : https://prove2.me/theorems/47944340-5523-5ff3-a610-8fbc2ad02f5f
-- title:
--   Gdot Self
-- statement:
--   Definitions and structural lemmas for Gdot Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdicExtensionMatrices/GdotSelf.lean

import Definitions.hex_2e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicContMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
def gdot (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2
variable {A : Type} [CommRing A] {𝓡 : Subring (M4 A)}
end UpperTheory.V.Ws


