-- Prove2me | Definitions.hex_1e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisSlTwoActionModularFunctionRingOfCongrStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisSlTwoActionModularFunctionRingOfCongrStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:45.376272+00:00
-- url     : https://prove2.me/theorems/1e267673-7f2f-5830-9d5c-ffa14ea3375d
-- title:
--   Galois Sl Two Action Modular Function Ring Of Congr Statement
-- statement:
--   Definitions and structural lemmas for Galois Sl Two Action Modular Function Ring Of Congr Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisSlTwoActionModularFunctionRingOfCongrStatement.lean

import Mathlib
import Definitions.hex_73.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisSlTwoActionModularFunctionRingOfCongr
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


