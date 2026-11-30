-- Prove2me | Definitions.hex_83.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixRepOfUniversalAlt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixRepOfUniversalAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:40:21.844679+00:00
-- url     : https://prove2.me/theorems/83121af5-78f5-507e-a941-363e29d9fbbe
-- title:
--   Hom Fix Rep Of Universal Alt
-- statement:
--   Definitions and structural lemmas for Hom Fix Rep Of Universal Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomFixRepOfUniversalAlt.lean

import Mathlib
import Definitions.hex_c4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfGroupPullbackDataBase
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
namespace GlobalTheory.EndLoc.HomGlue
variable {S : Scheme.{0}} {A B : Over S} [GrpObj A] [GrpObj B] {L : LB A.left} {M : LB B.left}
end GlobalTheory.EndLoc.HomGlue


