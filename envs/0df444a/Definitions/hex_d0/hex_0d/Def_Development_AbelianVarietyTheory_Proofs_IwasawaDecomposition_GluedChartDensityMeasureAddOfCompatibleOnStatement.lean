-- Prove2me | Definitions.hex_d0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOnStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOnStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:12.021665+00:00
-- url     : https://prove2.me/theorems/d00d45f6-34d5-505e-8ba3-fbdc96abb041
-- title:
--   Glued Chart Density Measure Add Of Compatible On Statement
-- statement:
--   Definitions and structural lemmas for Glued Chart Density Measure Add Of Compatible On Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GluedChartDensityMeasureAddOfCompatibleOnStatement.lean

import Mathlib
import Definitions.hex_b0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOn
import Mathlib
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChartMeasApplyOfSubset
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.ChartGlue
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ENNReal


