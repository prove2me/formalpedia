-- Prove2me | Definitions.hex_ab.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_GspLift
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_GspLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:52:26.600358+00:00
-- url     : https://prove2.me/theorems/abd841b4-1715-599c-bb1d-bb5c9fde831e
-- title:
--   Gsp Lift
-- statement:
--   Definitions and structural lemmas for Gsp Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdjointCoefficients/GspLift.lean

import Definitions.hex_6e.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointCoefficients_ContLift
import Definitions.hex_d2.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
def corr {A : Type} [CommRing A] (c n : A) (y : M4 A) : M4 A := y * (1 - c • (adj y * y - n • 1))


