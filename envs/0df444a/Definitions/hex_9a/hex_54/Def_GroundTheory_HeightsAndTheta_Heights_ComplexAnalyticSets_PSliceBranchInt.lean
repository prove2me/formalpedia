-- Prove2me | Definitions.hex_9a.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBranchInt
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBranchInt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T09:43:06.576332+00:00
-- url     : https://prove2.me/theorems/9a543c60-336b-5a08-988c-757e6d37cb66
-- title:
--   PSlice Branch Int
-- statement:
--   Definitions and structural lemmas for PSlice Branch Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBranchInt.lean

import Mathlib
import Definitions.hex_be.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBranchInt
import Definitions.hex_01.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StParamChartInt
import Definitions.hex_f9.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchProperAtPoint
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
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
noncomputable section
namespace SliceBranchInt
open ReciprocityTheory.AnForm.A (hypIncl)
end SliceBranchInt
end
end GroundTheory.Heights₂.Heights


