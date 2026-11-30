-- Prove2me | Definitions.hex_c0.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsInGenericFibre
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsInGenericFibre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:23:13.306574+00:00
-- url     : https://prove2.me/theorems/c0f9ef7a-80b4-531f-ba2b-a32f9c557ec5
-- title:
--   Generic Points In Generic Fibre
-- statement:
--   Definitions and structural lemmas for Generic Points In Generic Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericPointsInGenericFibre.lean

import Mathlib
import Definitions.hex_7d.hex_dc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MlLift
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_62.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_WchartLePreimage
import Definitions.hex_59.hex_b5.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenOfFibreId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.M0
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompanionTheory.Ar.M0
end GlobalTheory.CompanionTheory.Ar.M0


