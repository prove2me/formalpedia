-- Prove2me | Definitions.hex_d7.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WeightedEntrySubMemIdeal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WeightedEntrySubMemIdeal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:03:32.475182+00:00
-- url     : https://prove2.me/theorems/d7985953-8fa1-4b0f-82a8-f7cc3fd70701
-- title:
--   Weighted Entry Sub Mem Ideal
-- statement:
--   Definitions and structural lemmas for Weighted Entry Sub Mem Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WeightedEntrySubMemIdeal.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
section SlopeTestRemainingChoices
variable {O R D : Type} [CommRing O] [CommRing R] [Algebra O R] [Group D]
end SlopeTestRemainingChoices


