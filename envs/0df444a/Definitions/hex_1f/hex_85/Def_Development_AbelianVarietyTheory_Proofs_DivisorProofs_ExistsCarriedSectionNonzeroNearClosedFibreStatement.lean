-- Prove2me | Definitions.hex_1f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionNonzeroNearClosedFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionNonzeroNearClosedFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:35:59.348371+00:00
-- url     : https://prove2.me/theorems/1f854452-2d38-56c3-ad19-04264d7ededb
-- title:
--   Exists Carried Section Nonzero Near Closed Fibre Statement
-- statement:
--   Definitions and structural lemmas for Exists Carried Section Nonzero Near Closed Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCarriedSectionNonzeroNearClosedFibreStatement.lean

import Mathlib
import Definitions.hex_79.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionNonzeroNearClosedFibre
import Mathlib
import Definitions.hex_44.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarried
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


