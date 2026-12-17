-- Prove2me | Definitions.hex_f1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameFormOfLeviCombinationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameFormOfLeviCombinationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:33:45.062238+00:00
-- url     : https://prove2.me/theorems/f1b98070-6020-57d5-9f5c-c1f16b875226
-- title:
--   Same Form Of Levi Combination Statement
-- statement:
--   Definitions and structural lemmas for Same Form Of Levi Combination Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SameFormOfLeviCombinationStatement.lean

import Mathlib
import Definitions.hex_08.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameFormOfLeviCombination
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


