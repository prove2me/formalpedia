-- Prove2me | Definitions.hex_80.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsValueOverPoint
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsValueOverPoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:53:30.211728+00:00
-- url     : https://prove2.me/theorems/80264a9d-2b55-5c6e-a18c-a722c238349e
-- title:
--   Constants Value Over Point
-- statement:
--   Definitions and structural lemmas for Constants Value Over Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ConstantsValueOverPoint.lean

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
namespace GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.OverVal
end GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.OverVal
namespace GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
open GlobalTheory.CompanionTheory.Ar.RootHt.ArchB OverVal
end GlobalTheory.CompanionTheory.Ar.Cusp.FamEx


