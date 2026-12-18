-- Prove2me | Definitions.hex_e3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAbelianPartsOfUniformisedRetractStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAbelianPartsOfUniformisedRetractStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T22:51:52.669618+00:00
-- url     : https://prove2.me/theorems/e3bc37ee-00cf-5c7d-a9e6-542110f3d3d9
-- title:
--   Adjoint Abelian Parts Of Uniformised Retract Statement
-- statement:
--   Definitions and structural lemmas for Adjoint Abelian Parts Of Uniformised Retract Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointAbelianPartsOfUniformisedRetractStatement.lean

import Mathlib
import Definitions.hex_16.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAbelianPartsOfUniformisedRetract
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


