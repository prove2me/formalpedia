-- Prove2me | Definitions.hex_00.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierEqOfPrimitiveAdjointBundleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierEqOfPrimitiveAdjointBundleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:53:34.746054+00:00
-- url     : https://prove2.me/theorems/009aa318-1dcd-5bc6-89c8-a8ead411c8ef
-- title:
--   Theta Multiplier Eq Of Primitive Adjoint Bundle Statement
-- statement:
--   Definitions and structural lemmas for Theta Multiplier Eq Of Primitive Adjoint Bundle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMultiplierEqOfPrimitiveAdjointBundleStatement.lean

import Mathlib
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMultiplierEqOfPrimitiveAdjointBundle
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


