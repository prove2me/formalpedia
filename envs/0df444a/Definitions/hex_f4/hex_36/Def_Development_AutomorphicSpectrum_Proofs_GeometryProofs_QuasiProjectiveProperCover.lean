-- Prove2me | Definitions.hex_f4.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QuasiProjectiveProperCover
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_QuasiProjectiveProperCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:58:54.192328+00:00
-- url     : https://prove2.me/theorems/f4361c91-cd63-5c8d-b3e8-f4f323d6b11b
-- title:
--   Quasi Projective Proper Cover
-- statement:
--   Definitions and structural lemmas for Quasi Projective Proper Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/QuasiProjectiveProperCover.lean

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_e7.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChowLemmaQuasiProjectiveStatement
import Definitions.hex_56.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NoetherianIntegralClosedCoverStatement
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


