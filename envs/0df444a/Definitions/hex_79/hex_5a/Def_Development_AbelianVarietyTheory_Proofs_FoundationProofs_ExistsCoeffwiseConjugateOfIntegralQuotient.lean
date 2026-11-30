-- Prove2me | Definitions.hex_79.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoeffwiseConjugateOfIntegralQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoeffwiseConjugateOfIntegralQuotient
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:23:01.350476+00:00
-- url     : https://prove2.me/theorems/795a57ef-9a0a-534a-b838-1fbf0a1bf2d3
-- title:
--   Exists Coeffwise Conjugate Of Integral Quotient
-- statement:
--   Definitions and structural lemmas for Exists Coeffwise Conjugate Of Integral Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCoeffwiseConjugateOfIntegralQuotient.lean

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_bf.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QExpansionsCoeffwiseConjugateRingClosure
import Definitions.hex_0f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQOfIntegralQuotStatement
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
noncomputable section
namespace GlobalTheory.FN
end GlobalTheory.FN


