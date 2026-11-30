-- Prove2me | Definitions.hex_02.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Imports
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Imports
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:01.57054+00:00
-- url     : https://prove2.me/theorems/02e6171d-dcdc-5763-b6a6-dc3cd9c6231e
-- title:
--   Imports
-- statement:
--   Definitions and structural lemmas for Imports, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/Imports.lean

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_25.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_NormIteratedFDerivCompLeOfIsOpen
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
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
open Filter Topology Metric Set
open scoped ContDiff
open ReciprocityTheory.AnForm.A (Mollifier molli shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errorWithLinear)
noncomputable section
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


