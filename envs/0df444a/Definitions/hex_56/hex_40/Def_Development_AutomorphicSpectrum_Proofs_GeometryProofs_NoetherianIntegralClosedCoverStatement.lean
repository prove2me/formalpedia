-- Prove2me | Definitions.hex_56.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NoetherianIntegralClosedCoverStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_NoetherianIntegralClosedCoverStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:46:20.722308+00:00
-- url     : https://prove2.me/theorems/56402b34-903c-59bb-8f1a-282c9a2504dd
-- title:
--   Noetherian Integral Closed Cover Statement
-- statement:
--   Definitions and structural lemmas for Noetherian Integral Closed Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NoetherianIntegralClosedCoverStatement.lean

import Mathlib
import Definitions.hex_c9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NoetherianIntegralClosedCover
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


