-- Prove2me | Definitions.hex_37.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocks
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocks
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:49.813612+00:00
-- url     : https://prove2.me/theorems/372080d4-5e0d-4a35-a914-5ba18d611474
-- title:
--   Coords Join Blocks
-- statement:
--   Definitions and structural lemmas for Coords Join Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsJoinBlocks.lean

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_73.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsCoordTieStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.AddBlockMulti
open GlobalTheory.CompanionTheory.Ar.ProjCoord
section Reindex
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
end Reindex
section OpenImm
variable {X Y : Scheme.{0}} {Ω : Type} [Field Ω]
variable (ζ : Spec (CommRingCat.of Ω) ⟶ Y) (f : Y ⟶ X) [IsOpenImmersion f]
variable {ζ f}
end OpenImm
section Model
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
end Model
end GlobalTheory.CompanionTheory.Ar.AddBlockMulti


