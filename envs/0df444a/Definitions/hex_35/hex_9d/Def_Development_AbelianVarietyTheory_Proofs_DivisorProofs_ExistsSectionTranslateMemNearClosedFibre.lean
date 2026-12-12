-- Prove2me | Definitions.hex_35.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslateMemNearClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslateMemNearClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:51:20.922487+00:00
-- url     : https://prove2.me/theorems/359dc887-be61-589b-9b8d-59bbfdf57928
-- title:
--   Exists Section Translate Mem Near Closed Fibre
-- statement:
--   Definitions and structural lemmas for Exists Section Translate Mem Near Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionTranslateMemNearClosedFibre.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_30.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGroupSectionsDenseInFibresStatement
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
namespace GlobalTheory.MoveNear
end GlobalTheory.MoveNear


