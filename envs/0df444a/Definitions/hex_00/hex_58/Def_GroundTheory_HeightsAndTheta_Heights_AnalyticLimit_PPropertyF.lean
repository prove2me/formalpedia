-- Prove2me | Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:50:10.444744+00:00
-- url     : https://prove2.me/theorems/00580a16-1aa8-58b5-b20a-b6fc29fe740a
-- title:
--   PProperty F
-- statement:
--   Definitions and structural lemmas for PProperty F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax Mollifier)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errE errorWithLinear ell)
noncomputable section
section C2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end C2
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


