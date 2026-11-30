-- Prove2me | Definitions.hex_e3.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvAssoc
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_ConvAssoc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:00:16.089482+00:00
-- url     : https://prove2.me/theorems/e3ee869a-ad7a-5be0-9354-3b8538c898a1
-- title:
--   Conv Assoc
-- statement:
--   Definitions and structural lemmas for Conv Assoc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/ConvAssoc.lean

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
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


