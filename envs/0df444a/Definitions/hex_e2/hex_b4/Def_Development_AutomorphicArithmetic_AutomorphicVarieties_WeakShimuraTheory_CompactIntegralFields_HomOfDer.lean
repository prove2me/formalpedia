-- Prove2me | Definitions.hex_e2.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_HomOfDer
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_HomOfDer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:55:03.815139+00:00
-- url     : https://prove2.me/theorems/e2b4c7e9-fd32-50da-91a7-96979df5a63f
-- title:
--   Hom Of Der
-- statement:
--   Definitions and structural lemmas for Hom Of Der, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/CompactIntegralFields/HomOfDer.lean

import Definitions.hex_1e.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RedTan
import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_80.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedDim
import Definitions.hex_0f.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedDual
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws


