-- Prove2me | Definitions.hex_36.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoeffwiseConjugateOfIntegralQuotientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoeffwiseConjugateOfIntegralQuotientStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:35:33.543396+00:00
-- url     : https://prove2.me/theorems/3631c50e-8f72-40cc-9b02-54c2d3804ea7
-- title:
--   Exists Coeffwise Conjugate Of Integral Quotient Statement
-- statement:
--   Definitions and structural lemmas for Exists Coeffwise Conjugate Of Integral Quotient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCoeffwiseConjugateOfIntegralQuotientStatement.lean

import Mathlib
import Definitions.hex_79.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoeffwiseConjugateOfIntegralQuotient
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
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


