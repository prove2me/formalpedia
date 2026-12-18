-- Prove2me | Definitions.hex_4a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFamilyExpansionEqConstMulAlgClosure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFamilyExpansionEqConstMulAlgClosure
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T00:01:14.631687+00:00
-- url     : https://prove2.me/theorems/4a22e32c-e599-5444-83db-19feaee4dc74
-- title:
--   Integral Family Expansion Eq Const Mul Alg Closure
-- statement:
--   Definitions and structural lemmas for Integral Family Expansion Eq Const Mul Alg Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralFamilyExpansionEqConstMulAlgClosure.lean

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_08.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraitInverseExpansionEquivariantLabelsStatement
import Definitions.hex_e1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivariantBijectionLargerClosedFieldStatement
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantBijectionsFamiliesSectionsDifferBySca
import Definitions.hex_b3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueFieldExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


