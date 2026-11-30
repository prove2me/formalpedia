-- Prove2me | Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjLevelOne
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjLevelOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:21.433123+00:00
-- url     : https://prove2.me/theorems/31c0b960-1ea4-4461-8a86-a36c53fe54e5
-- title:
--   Exists Conj Level One
-- statement:
--   Definitions and structural lemmas for Exists Conj Level One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjLevelOne.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_e6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinDeltaQExpansionIntegrality
import Definitions.hex_5e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSLTwoPermutedModularFamilyAlgebraClosure
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFamConstLevelOne
import Definitions.hex_1f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModularFormLevelOneOfInvariantQExpansion
import Definitions.hex_bf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QExpansionsCoeffwiseConjugateRingClosure
import Definitions.hex_2e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularFormPolynomialE4E6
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


