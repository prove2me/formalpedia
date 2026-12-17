-- Prove2me | Definitions.hex_2f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCohomologousEvenFormsAlgebraClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCohomologousEvenFormsAlgebraClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:25:18.257664+00:00
-- url     : https://prove2.me/theorems/2f74a8f6-fbde-5656-8cf8-70fa21510e4a
-- title:
--   Dbar Cohomologous Even Forms Algebra Closed
-- statement:
--   Definitions and structural lemmas for Dbar Cohomologous Even Forms Algebra Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarCohomologousEvenFormsAlgebraClosed.lean

import Mathlib
import Definitions.hex_ad.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlas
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
set_option autoImplicit false
namespace GlobalTheory.ChernCalc
end GlobalTheory.ChernCalc


