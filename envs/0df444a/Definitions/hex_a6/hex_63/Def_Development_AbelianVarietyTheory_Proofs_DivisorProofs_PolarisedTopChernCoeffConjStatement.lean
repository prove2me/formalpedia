-- Prove2me | Definitions.hex_a6.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffConjStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffConjStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T18:58:36.306093+00:00
-- url     : https://prove2.me/theorems/a6636e83-ebb8-56bb-babb-632216387a25
-- title:
--   Polarised Top Chern Coeff Conj Statement
-- statement:
--   Definitions and structural lemmas for Polarised Top Chern Coeff Conj Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffConjStatement.lean

import Mathlib
import Definitions.hex_ec.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffConj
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


