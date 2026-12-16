-- Prove2me | Definitions.hex_e1.hex_b0.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_StFormB
-- name    : Development_WeilBound_CoreStatements_MultihomogeneousSquares_StFormB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:19:02.232256+00:00
-- url     : https://prove2.me/theorems/e1b0b767-5fbe-57e1-b5c3-a4f71e68864a
-- title:
--   St Form B
-- statement:
--   Definitions and structural lemmas for St Form B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/StFormB.lean

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_fa.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptMultihomogForm
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_ef.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalSchemeCoordsInjectiveStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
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
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
end SquareStatements


