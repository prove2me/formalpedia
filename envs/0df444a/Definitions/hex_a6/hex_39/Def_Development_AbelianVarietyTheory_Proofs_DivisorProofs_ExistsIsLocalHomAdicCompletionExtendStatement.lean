-- Prove2me | Definitions.hex_a6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalHomAdicCompletionExtendStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalHomAdicCompletionExtendStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:44:05.885884+00:00
-- url     : https://prove2.me/theorems/a639af1f-483d-53f8-8c70-587ac882ce20
-- title:
--   Exists Is Local Hom Adic Completion Extend Statement
-- statement:
--   Definitions and structural lemmas for Exists Is Local Hom Adic Completion Extend Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsLocalHomAdicCompletionExtendStatement.lean

import Mathlib
import Definitions.hex_b0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLocalHomAdicCompletionExtend
import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_bb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PadicIntermediateFieldIntRingCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


