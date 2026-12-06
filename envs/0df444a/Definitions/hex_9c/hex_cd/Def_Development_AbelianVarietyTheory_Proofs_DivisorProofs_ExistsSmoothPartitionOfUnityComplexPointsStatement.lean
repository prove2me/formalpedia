-- Prove2me | Definitions.hex_9c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothPartitionOfUnityComplexPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothPartitionOfUnityComplexPointsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:55:34.788519+00:00
-- url     : https://prove2.me/theorems/9ccd0daf-b5f2-5890-92d4-4c60d87019b0
-- title:
--   Exists Smooth Partition Of Unity Complex Points Statement
-- statement:
--   Definitions and structural lemmas for Exists Smooth Partition Of Unity Complex Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothPartitionOfUnityComplexPointsStatement.lean

import Mathlib
import Definitions.hex_07.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothPartitionOfUnityComplexPoints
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


