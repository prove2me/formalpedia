-- Prove2me | Definitions.hex_4e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionPullbackEqDegreeMulIntersection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionPullbackEqDegreeMulIntersection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:29:28.059482+00:00
-- url     : https://prove2.me/theorems/4e8f5df4-acbc-5e9d-8745-f4a7e13df737
-- title:
--   Intersection Pullback Eq Degree Mul Intersection
-- statement:
--   Definitions and structural lemmas for Intersection Pullback Eq Degree Mul Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionPullbackEqDegreeMulIntersection.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionPullbackIsogenyEqDegreeMulStatement
import Definitions.hex_08.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackNotSurjectiveEqZeroStatement
import Definitions.hex_10.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteOfSurjectiveOfDimEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AV.AbVar
end GlobalTheory.AV.AbVar


