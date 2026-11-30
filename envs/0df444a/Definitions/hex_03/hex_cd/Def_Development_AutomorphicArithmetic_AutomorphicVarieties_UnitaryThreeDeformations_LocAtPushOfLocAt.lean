-- Prove2me | Definitions.hex_03.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtPushOfLocAt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LocAtPushOfLocAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:02:52.456228+00:00
-- url     : https://prove2.me/theorems/03cd2e73-2e44-5706-9244-e7cb8f6facda
-- title:
--   Loc At Push Of Loc At
-- statement:
--   Definitions and structural lemmas for Loc At Push Of Loc At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/LocAtPushOfLocAt.lean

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
variable {O R R' D : Type} [CommRing O] [CommRing R] [Algebra O R] [CommRing R'] [Algebra O R'] [Group D]
variable [IsLocalRing O] [IsCO O R] [IsCO O R']
end SlopeTestRemainingChoices


