-- Prove2me | Definitions.hex_d3.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullLevelFiniteExtension
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullLevelFiniteExtension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:38:55.04391+00:00
-- url     : https://prove2.me/theorems/d31f01a8-0fc1-5ffe-ac12-92d114412528
-- title:
--   Exists Full Level Finite Extension
-- statement:
--   Definitions and structural lemmas for Exists Full Level Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsFullLevelFiniteExtension.lean

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_58.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoBaseChangeStatement
import Definitions.hex_71.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TateIsoPullbackEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompanionTheory.Ar.XR.LevelPt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.CompanionTheory.Ar.XR.LevelPt
namespace GlobalTheory.CompanionTheory.Ar.XR
end GlobalTheory.CompanionTheory.Ar.XR


