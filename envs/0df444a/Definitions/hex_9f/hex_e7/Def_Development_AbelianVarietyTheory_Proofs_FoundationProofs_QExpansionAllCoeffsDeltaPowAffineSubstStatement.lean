-- Prove2me | Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionAllCoeffsDeltaPowAffineSubstStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionAllCoeffsDeltaPowAffineSubstStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:03:26.25471+00:00
-- url     : https://prove2.me/theorems/9fe7c3ed-c5d9-4d4c-9720-b01ec0d44349
-- title:
--   QExpansion All Coeffs Delta Pow Affine Subst Statement
-- statement:
--   Definitions and structural lemmas for QExpansion All Coeffs Delta Pow Affine Subst Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionAllCoeffsDeltaPowAffineSubstStatement.lean

import Mathlib
import Definitions.hex_70.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionAllCoeffsDeltaPowAffineSubst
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


