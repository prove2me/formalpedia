-- Prove2me | Definitions.hex_ab.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoDiagConjCongruenceLiftLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoDiagConjCongruenceLiftLevelStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:03:59.383786+00:00
-- url     : https://prove2.me/theorems/ab4a2633-b1ba-4d25-9d82-7421f0257efd
-- title:
--   Sl Two Diag Conj Congruence Lift Level Statement
-- statement:
--   Definitions and structural lemmas for Sl Two Diag Conj Congruence Lift Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlTwoDiagConjCongruenceLiftLevelStatement.lean

import Mathlib
import Definitions.hex_cc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoDiagConjCongruenceLiftLevel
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


