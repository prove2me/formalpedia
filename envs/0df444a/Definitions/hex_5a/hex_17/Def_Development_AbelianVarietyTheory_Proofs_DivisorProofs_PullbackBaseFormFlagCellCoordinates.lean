-- Prove2me | Definitions.hex_5a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackBaseFormFlagCellCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackBaseFormFlagCellCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:50:51.675612+00:00
-- url     : https://prove2.me/theorems/5a17e6bc-51ba-5165-83bc-cd6217e2a29a
-- title:
--   Pullback Base Form Flag Cell Coordinates
-- statement:
--   Definitions and structural lemmas for Pullback Base Form Flag Cell Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackBaseFormFlagCellCoordinates.lean

import Mathlib
import Definitions.hex_0d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellCoordinatesContDiffAtEtaleChartStatement
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_bd.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasPullbackEqChartExpression
import Definitions.hex_7c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VarietyComplexPointsMapIsHolomorphicStatement
import Definitions.hex_6d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackComplexFormsLinearMapCompLinearStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagCell2
end GlobalTheory.FlagCell2


