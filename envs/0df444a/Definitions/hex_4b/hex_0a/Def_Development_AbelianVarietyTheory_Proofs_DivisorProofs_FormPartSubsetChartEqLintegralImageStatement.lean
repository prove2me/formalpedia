-- Prove2me | Definitions.hex_4b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartSubsetChartEqLintegralImageStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartSubsetChartEqLintegralImageStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:46:43.074206+00:00
-- url     : https://prove2.me/theorems/4b0aae73-5f3e-5c2b-bb91-b3c03154acb0
-- title:
--   Form Part Subset Chart Eq Lintegral Image Statement
-- statement:
--   Definitions and structural lemmas for Form Part Subset Chart Eq Lintegral Image Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormPartSubsetChartEqLintegralImageStatement.lean

import Mathlib
import Definitions.hex_ee.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartSubsetChartEqLintegralImage
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical


