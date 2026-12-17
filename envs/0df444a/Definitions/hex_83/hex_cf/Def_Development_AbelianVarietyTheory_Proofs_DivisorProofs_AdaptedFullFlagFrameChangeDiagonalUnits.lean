-- Prove2me | Definitions.hex_83.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFullFlagFrameChangeDiagonalUnits
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFullFlagFrameChangeDiagonalUnits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:46:45.660515+00:00
-- url     : https://prove2.me/theorems/83cfaea0-e886-51f3-bef5-89cd61d20903
-- title:
--   Adapted Full Flag Frame Change Diagonal Units
-- statement:
--   Definitions and structural lemmas for Adapted Full Flag Frame Change Diagonal Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFullFlagFrameChangeDiagonalUnits.lean

import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
namespace GlobalTheory.FlagChange
end GlobalTheory.FlagChange


