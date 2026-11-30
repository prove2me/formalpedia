-- Prove2me | Definitions.hex_27.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldConstAndQuotientStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldConstAndQuotientStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:19.366677+00:00
-- url     : https://prove2.me/theorems/270765ce-1094-5f64-b9f9-cfbd18f99250
-- title:
--   Modular Function Fraction Field Const And Quotient Statement
-- statement:
--   Definitions and structural lemmas for Modular Function Fraction Field Const And Quotient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularFunctionFractionFieldConstAndQuotientStatement.lean

import Mathlib
import Definitions.hex_7d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldConstAndQuotient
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


