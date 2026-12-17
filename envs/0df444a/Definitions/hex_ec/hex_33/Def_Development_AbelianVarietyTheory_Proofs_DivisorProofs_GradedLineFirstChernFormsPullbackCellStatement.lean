-- Prove2me | Definitions.hex_ec.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineFirstChernFormsPullbackCellStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineFirstChernFormsPullbackCellStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:25:10.658927+00:00
-- url     : https://prove2.me/theorems/ec337f97-4622-5cc0-84c9-3de143c98c42
-- title:
--   Graded Line First Chern Forms Pullback Cell Statement
-- statement:
--   Definitions and structural lemmas for Graded Line First Chern Forms Pullback Cell Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedLineFirstChernFormsPullbackCellStatement.lean

import Mathlib
import Definitions.hex_95.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineFirstChernFormsPullbackCell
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


