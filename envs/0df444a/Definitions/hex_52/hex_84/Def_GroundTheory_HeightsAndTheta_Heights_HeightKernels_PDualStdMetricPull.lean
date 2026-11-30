-- Prove2me | Definitions.hex_52.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdMetricPull
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStdMetricPull
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:48:15.49723+00:00
-- url     : https://prove2.me/theorems/52849085-4df7-59d3-b0a4-e46745f131e4
-- title:
--   PDual Std Metric Pull
-- statement:
--   Definitions and structural lemmas for PDual Std Metric Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStdMetricPull.lean

import Mathlib
import Definitions.hex_89.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_SingleMemDualLatticeStandard
import Definitions.hex_5d.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualPtsOnPlane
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 NumberField Matrix
noncomputable section
namespace StandardDualMetricPullback
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
end StandardDualMetricPullback
end
end GroundTheory.Heights₂.Heights


