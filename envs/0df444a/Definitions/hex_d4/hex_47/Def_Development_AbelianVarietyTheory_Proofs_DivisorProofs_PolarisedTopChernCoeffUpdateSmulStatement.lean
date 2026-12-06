-- Prove2me | Definitions.hex_d4.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffUpdateSmulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffUpdateSmulStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:00:10.506593+00:00
-- url     : https://prove2.me/theorems/d447b94b-6d06-5e77-b300-6db1a4be88b0
-- title:
--   Polarised Top Chern Coeff Update Smul Statement
-- statement:
--   Definitions and structural lemmas for Polarised Top Chern Coeff Update Smul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffUpdateSmulStatement.lean

import Mathlib
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffUpdateSmul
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


