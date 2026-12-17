-- Prove2me | Definitions.hex_7c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellCoordinatesContDiffAtEtaleChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellCoordinatesContDiffAtEtaleChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:44:39.410907+00:00
-- url     : https://prove2.me/theorems/7cc2a219-1543-5a47-bc1f-cd848ecc5898
-- title:
--   Flag Cell Coordinates Cont Diff At Etale Chart
-- statement:
--   Definitions and structural lemmas for Flag Cell Coordinates Cont Diff At Etale Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCellCoordinatesContDiffAtEtaleChart.lean

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_f8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenFlagBundleCellAndCoordsRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
namespace GlobalTheory.FlagCell2
open GlobalTheory.Points GlobalTheory.ChartGlue
end GlobalTheory.FlagCell2


