-- Prove2me | Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericExtendsOverOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericExtendsOverOpenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:07:24.412422+00:00
-- url     : https://prove2.me/theorems/8130d787-67bf-5017-b380-1f9e2c30079c
-- title:
--   Abelian Generic Extends Over Open Statement
-- statement:
--   Definitions and structural lemmas for Abelian Generic Extends Over Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianGenericExtendsOverOpenStatement.lean

import Mathlib
import Definitions.hex_0b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericExtendsOverOpen
import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_c1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum
attribute [local instance] Over.cartesianMonoidalCategory


