-- Prove2me | Definitions.hex_df.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutBoundary
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutBoundary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:37:28.596053+00:00
-- url     : https://prove2.me/theorems/df44422f-0044-4c21-b030-9f6d846421ce
-- title:
--   PSlice Cut Boundary
-- statement:
--   Definitions and structural lemmas for PSlice Cut Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutBoundary.lean

import Mathlib
import Definitions.hex_16.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutBoundary
import Definitions.hex_f6.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBoundaryBound
import Definitions.hex_fd.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
end GroundTheory.Heights₂.Heights


