-- Prove2me | Definitions.hex_64.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorMumfordBundleIsoOfGeneratorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorMumfordBundleIsoOfGeneratorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:52:16.086892+00:00
-- url     : https://prove2.me/theorems/642227e5-9872-5e0a-9d79-d33268924d3a
-- title:
--   Exists Tensor Mumford Bundle Iso Of Generator Statement
-- statement:
--   Definitions and structural lemmas for Exists Tensor Mumford Bundle Iso Of Generator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorMumfordBundleIsoOfGeneratorStatement.lean

import Mathlib
import Definitions.hex_f8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorMumfordBundleIsoOfGenerator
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


