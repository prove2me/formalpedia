-- Prove2me | Definitions.hex_3b.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FlagLoc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FlagLoc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:43:18.061548+00:00
-- url     : https://prove2.me/theorems/3b0cdab6-bc96-554d-bc90-2f83c7bf60a8
-- title:
--   Flag Loc
-- statement:
--   Definitions and structural lemmas for Flag Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FlagLoc.lean

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_OrdExt
import Definitions.hex_97.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagTriangular
import Definitions.hex_97.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagNeZero
import Definitions.hex_08.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CoiConjSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr


