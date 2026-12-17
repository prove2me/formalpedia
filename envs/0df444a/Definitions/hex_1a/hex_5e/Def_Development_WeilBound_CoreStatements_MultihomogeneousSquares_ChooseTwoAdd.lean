-- Prove2me | Definitions.hex_1a.hex_5e.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_ChooseTwoAdd
-- name    : Development_WeilBound_CoreStatements_MultihomogeneousSquares_ChooseTwoAdd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:06:08.913343+00:00
-- url     : https://prove2.me/theorems/1a5e3131-f616-5bce-9c64-adcd012b3d0f
-- title:
--   Choose Two Add
-- statement:
--   Definitions and structural lemmas for Choose Two Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/ChooseTwoAdd.lean

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_e6.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelExistsOfGivenStatement
import Definitions.hex_0e.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricExistsOfGivenStatement
import Definitions.hex_b0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelArithDimensionBoundaryStatement
import Definitions.hex_93.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataUniformisedStatement
import Definitions.hex_ec.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverDegreeOneRealisationStatement
import Definitions.hex_49.hex_17.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverRealisationPullbackStatement
import Definitions.hex_92.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdegStatement
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Definitions.hex_2e.hex_76.Def_Development_WeilBound_CoreStatements_FlagImmersions_SumFundOnRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SquareStatements
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights (antisymDegree)
end SquareStatements


