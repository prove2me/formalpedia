-- Prove2me | Definitions.hex_47.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionPullbackIsogenyEqDegreeMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionPullbackIsogenyEqDegreeMulStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:12:23.19987+00:00
-- url     : https://prove2.me/theorems/4753ff8f-f412-529c-b250-63e201b92b50
-- title:
--   Intersection Pullback Isogeny Eq Degree Mul Statement
-- statement:
--   Definitions and structural lemmas for Intersection Pullback Isogeny Eq Degree Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionPullbackIsogenyEqDegreeMulStatement.lean

import Mathlib
import Definitions.hex_79.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionPullbackIsogenyEqDegreeMul
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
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


