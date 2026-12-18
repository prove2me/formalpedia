-- Prove2me | Definitions.hex_ab.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomDegreeIntegerCombinationIsHomogeneous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomDegreeIntegerCombinationIsHomogeneous
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:56:11.431941+00:00
-- url     : https://prove2.me/theorems/ab61ac76-1240-5b66-aa81-c300f46cd9b2
-- title:
--   Hom Degree Integer Combination Is Homogeneous
-- statement:
--   Definitions and structural lemmas for Hom Degree Integer Combination Is Homogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomDegreeIntegerCombinationIsHomogeneous.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearQuadraticIsHomogeneous
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegOneLeftCompSelf
import Definitions.hex_f5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberMultilinearSymmStatement
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyTopSelfIntersectionAmplePosStatement
import Definitions.hex_6a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionPullbackEqDegreeMulIntersectionStatement
import Definitions.hex_73.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoSmulPullbackSymmetricClassIntegralCombinationStatement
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


