-- Prove2me | Definitions.hex_99.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandCc
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BandCc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:02:24.047134+00:00
-- url     : https://prove2.me/theorems/99d8adf5-1493-5bf0-89e5-84ad739b7e7e
-- title:
--   Band Cc
-- statement:
--   Definitions and structural lemmas for Band Cc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RealBands/BandCc.lean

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
open scoped Topology Pointwise


