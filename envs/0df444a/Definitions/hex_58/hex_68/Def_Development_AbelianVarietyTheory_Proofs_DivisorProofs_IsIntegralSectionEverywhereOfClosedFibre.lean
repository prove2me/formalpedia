-- Prove2me | Definitions.hex_58.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSectionEverywhereOfClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSectionEverywhereOfClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:08:47.412596+00:00
-- url     : https://prove2.me/theorems/58680917-9b26-5603-8ce2-00e763be7331
-- title:
--   Is Integral Section Everywhere Of Closed Fibre
-- statement:
--   Definitions and structural lemmas for Is Integral Section Everywhere Of Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralSectionEverywhereOfClosedFibre.lean

import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_48.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfIntegralAtFibreGenericPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


