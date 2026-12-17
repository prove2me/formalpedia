-- Prove2me | Definitions.hex_53.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopChartIndependentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopChartIndependentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:20:58.884699+00:00
-- url     : https://prove2.me/theorems/537f13d4-8e65-5111-bd37-409f49a05e3c
-- title:
--   Chern Top Chart Independent Statement
-- statement:
--   Definitions and structural lemmas for Chern Top Chart Independent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTopChartIndependentStatement.lean

import Mathlib
import Definitions.hex_76.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopChartIndependent
import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical


