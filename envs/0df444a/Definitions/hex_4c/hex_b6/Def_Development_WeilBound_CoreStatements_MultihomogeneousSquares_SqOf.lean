-- Prove2me | Definitions.hex_4c.hex_b6.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SqOf
-- name    : Development_WeilBound_CoreStatements_MultihomogeneousSquares_SqOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:23.84011+00:00
-- url     : https://prove2.me/theorems/4cb6679d-3560-5445-a98e-5fbc11f7e132
-- title:
--   Sq Of
-- statement:
--   Definitions and structural lemmas for Sq Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/SqOf.lean

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_2e.hex_76.Def_Development_WeilBound_CoreStatements_FlagImmersions_SumFundOnRoot
import Definitions.hex_f5.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerOriginVectorBundle
import Definitions.hex_c6.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootModelOriginCompatibilityStatement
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
end SquareStatements


