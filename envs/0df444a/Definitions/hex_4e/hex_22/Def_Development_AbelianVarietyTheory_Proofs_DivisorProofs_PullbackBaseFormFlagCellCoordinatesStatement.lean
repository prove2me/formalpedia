-- Prove2me | Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackBaseFormFlagCellCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackBaseFormFlagCellCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:35:08.979485+00:00
-- url     : https://prove2.me/theorems/4e2234ff-4fb1-5f34-9935-8fdcd93753ba
-- title:
--   Pullback Base Form Flag Cell Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Pullback Base Form Flag Cell Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackBaseFormFlagCellCoordinatesStatement.lean

import Mathlib
import Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackBaseFormFlagCellCoordinates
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


