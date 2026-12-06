-- Prove2me | Definitions.hex_19.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffSlotLinearStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffSlotLinearStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:13:26.91856+00:00
-- url     : https://prove2.me/theorems/19cb34ab-d085-5ef0-8aba-1c9b12263193
-- title:
--   Polarised Top Chern Coeff Slot Linear Statement
-- statement:
--   Definitions and structural lemmas for Polarised Top Chern Coeff Slot Linear Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffSlotLinearStatement.lean

import Mathlib
import Definitions.hex_f1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffSlotLinear
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix


