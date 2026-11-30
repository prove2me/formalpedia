-- Prove2me | Definitions.hex_d3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspExpansionCoeffConjOfQExpansionConj
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspExpansionCoeffConjOfQExpansionConj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:13:47.289983+00:00
-- url     : https://prove2.me/theorems/d32dac70-55e4-51f2-9883-6cf7df4585f0
-- title:
--   Cusp Expansion Coeff Conj Of QExpansion Conj
-- statement:
--   Definitions and structural lemmas for Cusp Expansion Coeff Conj Of QExpansion Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspExpansionCoeffConjOfQExpansionConj.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspExpansionDiscriminantIntegerLeadingOneStatement
import Definitions.hex_59.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspExpansionAtInfinityPropertiesStatement
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHahnSeriesOfHasQStatement
import Definitions.hex_e8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHahnSeriesScaleTwistRingHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
namespace GlobalTheory.FN
end GlobalTheory.FN


