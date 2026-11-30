-- Prove2me | Definitions.hex_16.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsModularFunctionTowerAlgebraicCoefficientsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsModularFunctionTowerAlgebraicCoefficientsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T17:15:16.66906+00:00
-- url     : https://prove2.me/theorems/16a7b004-0ce3-50ae-b3f5-4051563e64e2
-- title:
--   Exists Modular Function Tower Algebraic Coefficients Statement
-- statement:
--   Definitions and structural lemmas for Exists Modular Function Tower Algebraic Coefficients Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsModularFunctionTowerAlgebraicCoefficientsStatement.lean

import Mathlib
import Definitions.hex_1b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsModularFunctionTowerAlgebraicCoefficients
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


