-- Prove2me | Definitions.hex_89.hex_2e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Unfold
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_Unfold
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:15:03.269141+00:00
-- url     : https://prove2.me/theorems/892ee8a9-2fe2-56de-b7b3-fba1ab7cf73a
-- title:
--   Unfold
-- statement:
--   Definitions and structural lemmas for Unfold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/Unfold.lean

import Mathlib
import Definitions.hex_87.hex_ab.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_IsBand
import Definitions.hex_99.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandCc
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


