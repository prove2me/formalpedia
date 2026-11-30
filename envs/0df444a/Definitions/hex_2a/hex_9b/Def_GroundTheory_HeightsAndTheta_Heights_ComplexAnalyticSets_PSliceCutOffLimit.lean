-- Prove2me | Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutOffLimit
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutOffLimit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:23.796161+00:00
-- url     : https://prove2.me/theorems/2a9b2742-67a6-5ab2-96df-13f091e6dfec
-- title:
--   PSlice Cut Off Limit
-- statement:
--   Definitions and structural lemmas for PSlice Cut Off Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutOffLimit.lean

import Mathlib
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_16.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutBoundary
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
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


