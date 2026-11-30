-- Prove2me | Definitions.hex_81.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshNormalFrameQuadraticComparisonStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshNormalFrameQuadraticComparisonStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:25:13.623539+00:00
-- url     : https://prove2.me/theorems/81d330f3-ca84-567e-9080-e105a2e8b8a9
-- title:
--   Psh Normal Frame Quadratic Comparison Statement
-- statement:
--   Definitions and structural lemmas for Psh Normal Frame Quadratic Comparison Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshNormalFrameQuadraticComparisonStatement.lean

import Mathlib
import Definitions.hex_36.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshNormalFrameQuadraticComparison
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff


