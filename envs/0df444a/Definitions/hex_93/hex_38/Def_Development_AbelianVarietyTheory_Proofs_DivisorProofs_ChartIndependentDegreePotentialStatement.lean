-- Prove2me | Definitions.hex_93.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIndependentDegreePotentialStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIndependentDegreePotentialStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:18:38.070536+00:00
-- url     : https://prove2.me/theorems/93385e9e-e200-5ab1-8dcf-9efd261d8cf7
-- title:
--   Chart Independent Degree Potential Statement
-- statement:
--   Definitions and structural lemmas for Chart Independent Degree Potential Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartIndependentDegreePotentialStatement.lean

import Mathlib
import Definitions.hex_c1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartIndependentDegreePotential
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


