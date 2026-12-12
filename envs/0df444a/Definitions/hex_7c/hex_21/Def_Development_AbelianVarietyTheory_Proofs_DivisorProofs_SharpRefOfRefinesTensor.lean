-- Prove2me | Definitions.hex_7c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpRefOfRefinesTensor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpRefOfRefinesTensor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:19:34.598951+00:00
-- url     : https://prove2.me/theorems/7c21a1bc-0d6c-5187-9e86-de7c3534d41c
-- title:
--   Sharp Ref Of Refines Tensor
-- statement:
--   Definitions and structural lemmas for Sharp Ref Of Refines Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SharpRefOfRefinesTensor.lean

import Mathlib
import Definitions.hex_56.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoCompPullbackIdValuesStatement
import Definitions.hex_64.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorMumfordBundleIsoOfGeneratorStatement
import Definitions.hex_38.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubePointsFstEqPartialSumsGrpPullbackStatement
import Definitions.hex_ab.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveValueOfRingElementPsiRelation
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.PolDeg GlobalTheory.CechPic
open GlobalTheory.Mum.PowData
open GlobalTheory.Mum.Two
noncomputable section
namespace GlobalTheory.Mum.PowData
end GlobalTheory.Mum.PowData


