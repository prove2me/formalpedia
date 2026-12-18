-- Prove2me | Definitions.hex_35.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedFrameNearClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedFrameNearClosedFibre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:58:07.304484+00:00
-- url     : https://prove2.me/theorems/358e2067-0c7d-5704-a70f-8dc0b42d62e6
-- title:
--   Exists Carried Frame Near Closed Fibre
-- statement:
--   Definitions and structural lemmas for Exists Carried Frame Near Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCarriedFrameNearClosedFibre.lean

import Mathlib
import Definitions.hex_44.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarried
import Definitions.hex_1f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionNonzeroNearClosedFibreStatement
import Definitions.hex_6a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameNearClosedFibrePointStatement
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
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


