-- Prove2me | Definitions.hex_53.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointFlagInCellOfFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointFlagInCellOfFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:35:01.79148+00:00
-- url     : https://prove2.me/theorems/53623fd6-d3b2-5bd8-b8fb-acaaf5d8dac8
-- title:
--   Exists Generic Point Flag In Cell Of Frame
-- statement:
--   Definitions and structural lemmas for Exists Generic Point Flag In Cell Of Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericPointFlagInCellOfFrame.lean

import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_42.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BearsFlagUnitriangularIffMemCellStatement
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
namespace GlobalTheory.FlagCell2.GenericCell
end GlobalTheory.FlagCell2.GenericCell


