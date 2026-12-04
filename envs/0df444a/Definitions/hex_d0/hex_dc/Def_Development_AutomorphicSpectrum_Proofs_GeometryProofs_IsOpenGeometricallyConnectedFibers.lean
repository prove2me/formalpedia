-- Prove2me | Definitions.hex_d0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOpenGeometricallyConnectedFibers
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOpenGeometricallyConnectedFibers
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:52:31.127788+00:00
-- url     : https://prove2.me/theorems/d0dc95dd-0ba3-514e-a046-a1112a89be6c
-- title:
--   Is Open Geometrically Connected Fibers
-- statement:
--   Definitions and structural lemmas for Is Open Geometrically Connected Fibers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsOpenGeometricallyConnectedFibers.lean

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_28.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricConnectednessGeneralizesStatement
import Definitions.hex_70.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConnectedFibersStableUnderSpecializationStatement
import Definitions.hex_5c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstructibleStableOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
namespace GlobalTheory.CompanionTheory.Ar.Approx
end GlobalTheory.CompanionTheory.Ar.Approx


