-- Prove2me | Definitions.hex_50.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeFromLocalMatrices
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeFromLocalMatrices
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:02:43.691149+00:00
-- url     : https://prove2.me/theorems/50579648-6bdd-52e7-9773-42f230420e51
-- title:
--   Glued Lattice From Local Matrices
-- statement:
--   Definitions and structural lemmas for Glued Lattice From Local Matrices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeFromLocalMatrices.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_94.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalIndexAtSinglePlaceStatement
import Definitions.hex_d9.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalIndexFrameLogDetStatement
import Definitions.hex_d6.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalIndexFrameLogNormStatement
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeFiniteIndexStatement
import Definitions.hex_67.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeLocalizationStatement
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
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
open GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L]
variable {n : ℕ}
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame


