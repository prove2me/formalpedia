-- Prove2me | Definitions.hex_95.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupClosedFibreFinsetInAffineOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupClosedFibreFinsetInAffineOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:44:23.517528+00:00
-- url     : https://prove2.me/theorems/956ae8ed-c26f-5433-8ccd-ba25f2e6916c
-- title:
--   Uniformised Group Closed Fibre Finset In Affine Open
-- statement:
--   Definitions and structural lemmas for Uniformised Group Closed Fibre Finset In Affine Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupClosedFibreFinsetInAffineOpen.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_27.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineOpenFinsetClosedFibreSemiAbelianStatement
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


