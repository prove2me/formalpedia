-- Prove2me | Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:26:05.813909+00:00
-- url     : https://prove2.me/theorems/16547587-8bf7-5dde-811a-b7c72dc14cd9
-- title:
--   Chain Map
-- statement:
--   Definitions and structural lemmas for Chain Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/ChainMap.lean

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
section
variable {R R' : Type} [CommRing R] [CommRing R'] {j : R →+* R'}
variable {ι Γ : Type} [Group Γ]
end


