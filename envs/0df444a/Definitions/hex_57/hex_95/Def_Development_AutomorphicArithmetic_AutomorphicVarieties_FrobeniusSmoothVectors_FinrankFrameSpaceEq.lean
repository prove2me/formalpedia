-- Prove2me | Definitions.hex_57.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FinrankFrameSpaceEq
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FinrankFrameSpaceEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:26:44.70192+00:00
-- url     : https://prove2.me/theorems/57956868-3e69-50cf-95c4-5d36149e6fb7
-- title:
--   Finrank Frame Space Eq
-- statement:
--   Definitions and structural lemmas for Finrank Frame Space Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/FinrankFrameSpaceEq.lean

import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_40.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgebraMapRangeSpanEqTopOfFiniteGenerators
import Definitions.hex_62.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FinrankStructMapYRange
import Definitions.hex_97.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FinrankStructMapSRange
import Definitions.hex_62.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FramePointFiberNonempty
import Definitions.hex_69.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FramePointYCoordEq
import Definitions.hex_ff.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FramePointAlgCoordEq
import Definitions.hex_95.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrameFiberEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr


