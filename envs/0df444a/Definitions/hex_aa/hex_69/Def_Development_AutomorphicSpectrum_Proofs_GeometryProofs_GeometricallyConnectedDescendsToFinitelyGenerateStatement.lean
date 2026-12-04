-- Prove2me | Definitions.hex_aa.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricallyConnectedDescendsToFinitelyGenerateStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricallyConnectedDescendsToFinitelyGenerateStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T05:31:55.393881+00:00
-- url     : https://prove2.me/theorems/aa696648-cf7b-55dd-a3e4-e06afea15586
-- title:
--   Geometrically Connected Descends To Finitely Generate Statement
-- statement:
--   Definitions and structural lemmas for Geometrically Connected Descends To Finitely Generate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GeometricallyConnectedDescendsToFinitelyGenerateStatement.lean

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_ac.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricallyConnectedDescendsToFinitelyGenerate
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


