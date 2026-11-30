-- Prove2me | Definitions.hex_68.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldExpUpperTriangularStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldExpUpperTriangularStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T16:31:03.463722+00:00
-- url     : https://prove2.me/theorems/68180ccc-82bc-528e-a0c2-7ee003adf0ac
-- title:
--   Modular Function Fraction Field Exp Upper Triangular Statement
-- statement:
--   Definitions and structural lemmas for Modular Function Fraction Field Exp Upper Triangular Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularFunctionFractionFieldExpUpperTriangularStatement.lean

import Mathlib
import Definitions.hex_36.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldExpUpperTriangular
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


