-- Prove2me | Definitions.hex_6e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPrincipalTripleModelOfIsogenyDedekind
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPrincipalTripleModelOfIsogenyDedekind
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:48:17.16504+00:00
-- url     : https://prove2.me/theorems/6ec4548d-0d41-5cac-b28f-e2b7a6cba1e5
-- title:
--   Exists Principal Triple Model Of Isogeny Dedekind
-- statement:
--   Definitions and structural lemmas for Exists Principal Triple Model Of Isogeny Dedekind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsPrincipalTripleModelOfIsogenyDedekind.lean

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_79.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsogenyOfSurjectivePolAVStatement
import Definitions.hex_26.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsAbelianSchemeModelOfIsogenyDedekind
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SmoothOfRelativeDimensionOfFibre
import Definitions.hex_3f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTripleOfAbelianModelDedekindStatement
import Definitions.hex_86.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleOfGenericIsogenousDedekindStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory.CM
end GlobalTheory.CM


