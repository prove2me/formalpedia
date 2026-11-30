-- Prove2me | Definitions.hex_89.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffMemRangeOfIsRootStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffMemRangeOfIsRootStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:59.086188+00:00
-- url     : https://prove2.me/theorems/89c63176-5ff9-572e-81cc-cb824f07ace8
-- title:
--   Coeff Mem Range Of Is Root Statement
-- statement:
--   Definitions and structural lemmas for Coeff Mem Range Of Is Root Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffMemRangeOfIsRootStatement.lean

import Mathlib
import Definitions.hex_25.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffMemRangeOfIsRoot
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


