-- Prove2me | Definitions.hex_4f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSectionEverywhereOfClosedFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSectionEverywhereOfClosedFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:57:22.711515+00:00
-- url     : https://prove2.me/theorems/4f346705-1b8d-54ea-b226-949a96fb7ae7
-- title:
--   Is Integral Section Everywhere Of Closed Fibre Statement
-- statement:
--   Definitions and structural lemmas for Is Integral Section Everywhere Of Closed Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralSectionEverywhereOfClosedFibreStatement.lean

import Mathlib
import Definitions.hex_58.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSectionEverywhereOfClosedFibre
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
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


