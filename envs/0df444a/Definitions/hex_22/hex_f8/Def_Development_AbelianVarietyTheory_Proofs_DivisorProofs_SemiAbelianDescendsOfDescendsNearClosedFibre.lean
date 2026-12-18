-- Prove2me | Definitions.hex_22.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescendsOfDescendsNearClosedFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescendsOfDescendsNearClosedFibre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:19.620348+00:00
-- url     : https://prove2.me/theorems/22f8db0a-ffb0-5d4a-9e5a-dbe54755b081
-- title:
--   Semi Abelian Descends Of Descends Near Closed Fibre
-- statement:
--   Definitions and structural lemmas for Semi Abelian Descends Of Descends Near Closed Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianDescendsOfDescendsNearClosedFibre.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumOfDescendedMultiplicationStatement
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDescendsNearClosedFibreStatement
import Definitions.hex_a3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianDescentAlongProperSurjectiveStatement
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


