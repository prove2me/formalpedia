-- Prove2me | Definitions.hex_36.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSumAboveMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSumAboveMulStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:38:54.206542+00:00
-- url     : https://prove2.me/theorems/36e1ae2a-9070-508b-912a-583e8de6574b
-- title:
--   Has QExpansion Sum Above Mul Statement
-- statement:
--   Definitions and structural lemmas for Has QExpansion Sum Above Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasQExpansionSumAboveMulStatement.lean

import Mathlib
import Definitions.hex_37.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasQExpansionSumAboveMul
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


