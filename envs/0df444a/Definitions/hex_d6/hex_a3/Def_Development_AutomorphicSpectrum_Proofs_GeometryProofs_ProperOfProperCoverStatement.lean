-- Prove2me | Definitions.hex_d6.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperOfProperCoverStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperOfProperCoverStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:38:13.306467+00:00
-- url     : https://prove2.me/theorems/d6a37640-face-54a0-9e5d-cad50cac6be6
-- title:
--   Proper Of Proper Cover Statement
-- statement:
--   Definitions and structural lemmas for Proper Of Proper Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperOfProperCoverStatement.lean

import Mathlib
import Definitions.hex_2a.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperOfProperCover
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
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


