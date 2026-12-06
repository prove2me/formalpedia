-- Prove2me | Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetLeOfWeightedEntryBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetLeOfWeightedEntryBoundStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:56:01.313078+00:00
-- url     : https://prove2.me/theorems/ace7559e-f08b-52f0-9c5f-50b7e43c47e3
-- title:
--   Norm Det Le Of Weighted Entry Bound Statement
-- statement:
--   Definitions and structural lemmas for Norm Det Le Of Weighted Entry Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDetLeOfWeightedEntryBoundStatement.lean

import Mathlib
import Definitions.hex_ba.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetLeOfWeightedEntryBound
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


