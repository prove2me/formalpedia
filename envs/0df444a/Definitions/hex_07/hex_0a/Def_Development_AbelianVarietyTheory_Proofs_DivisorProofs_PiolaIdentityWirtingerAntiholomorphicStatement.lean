-- Prove2me | Definitions.hex_07.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityWirtingerAntiholomorphicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityWirtingerAntiholomorphicStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T18:58:05.767045+00:00
-- url     : https://prove2.me/theorems/070a105e-d914-52ea-b7e4-c26d6c9c53b0
-- title:
--   Piola Identity Wirtinger Antiholomorphic Statement
-- statement:
--   Definitions and structural lemmas for Piola Identity Wirtinger Antiholomorphic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiolaIdentityWirtingerAntiholomorphicStatement.lean

import Mathlib
import Definitions.hex_03.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityWirtingerAntiholomorphic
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


