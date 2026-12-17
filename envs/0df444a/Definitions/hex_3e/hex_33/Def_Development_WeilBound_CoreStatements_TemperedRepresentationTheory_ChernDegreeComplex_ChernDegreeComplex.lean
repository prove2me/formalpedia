-- Prove2me | Definitions.hex_3e.hex_33.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ChernDegreeComplex_ChernDegreeComplex
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ChernDegreeComplex_ChernDegreeComplex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:29:31.577641+00:00
-- url     : https://prove2.me/theorems/3e33a301-044b-5b7a-9a86-ed678a030145
-- title:
--   Chern Degree Complex
-- statement:
--   Definitions and structural lemmas for Chern Degree Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/ChernDegreeComplex/ChernDegreeComplex.lean

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_f1.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsPresents_abafc9138d90d841
import Definitions.hex_8f.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPresentationIndepStatement
import Definitions.hex_2d.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralPolynomialGrowthStatement
import Definitions.hex_0b.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntersectionNumberPolynomialStatement
import Definitions.hex_1c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperplaneTwistGloballyGeneratedStatement
import Definitions.hex_42.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChernIntegralEqIntersectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.Published.ArDegreeModel
namespace PositivityTheory.Tls2.Chern2
end PositivityTheory.Tls2.Chern2


