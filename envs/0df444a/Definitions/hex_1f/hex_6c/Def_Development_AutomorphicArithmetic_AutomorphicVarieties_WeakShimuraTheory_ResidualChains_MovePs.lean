-- Prove2me | Definitions.hex_1f.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidualChains_MovePs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidualChains_MovePs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:20.819565+00:00
-- url     : https://prove2.me/theorems/1f6c98c8-c633-5d3a-b6cd-83201871e711
-- title:
--   Move Ps
-- statement:
--   Definitions and structural lemmas for Move Ps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ResidualChains/MovePs.lean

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
def UpperTheory.V.Ws.Chain.uu {k : Type} [CommRing k] (y : k) : M4 k := !![1, 0, 0, 0; 0, 1, 0, 0; y, 0, 1, 0; 0, y, 0, 1]


