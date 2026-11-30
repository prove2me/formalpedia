-- Prove2me | Definitions.hex_95.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJInvariantInModularFunctionFractionFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJInvariantInModularFunctionFractionFieldStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:18:18.096528+00:00
-- url     : https://prove2.me/theorems/95ab4d75-bd61-53b7-803a-b454d7748a7a
-- title:
--   Exists JInvariant In Modular Function Fraction Field Statement
-- statement:
--   Definitions and structural lemmas for Exists JInvariant In Modular Function Fraction Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsJInvariantInModularFunctionFractionFieldStatement.lean

import Mathlib
import Definitions.hex_cf.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJInvariantInModularFunctionFractionField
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


