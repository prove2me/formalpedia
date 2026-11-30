-- Prove2me | Definitions.hex_71.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_Normal
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_Normal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:25:32.823133+00:00
-- url     : https://prove2.me/theorems/716f1513-6828-5a25-8c6e-05fc3f5f83da
-- title:
--   Normal
-- statement:
--   Definitions and structural lemmas for Normal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/Normal.lean

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_d9.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_HenselDiag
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
variable {R : Type} [CommRing R]
def sg (R : Type) [CommRing R] : Fin 4 → R := ![1, -1, 1, -1]
end


