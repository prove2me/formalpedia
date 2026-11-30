-- Prove2me | Definitions.hex_64.hex_8c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_OpLeHalf
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_OpLeHalf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:14:41.435138+00:00
-- url     : https://prove2.me/theorems/648c31b2-3b92-5016-9fc2-80ba06c1d4cc
-- title:
--   Op Le Half
-- statement:
--   Definitions and structural lemmas for Op Le Half, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/OpLeHalf.lean

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_1a.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Transl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter UpperTheory.Lit.Cusp
open scoped Topology


