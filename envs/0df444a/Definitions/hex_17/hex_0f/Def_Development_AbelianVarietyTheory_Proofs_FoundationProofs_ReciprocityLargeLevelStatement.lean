-- Prove2me | Definitions.hex_17.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReciprocityLargeLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReciprocityLargeLevelStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T16:43:55.502748+00:00
-- url     : https://prove2.me/theorems/170f6a72-a90d-5552-beac-2e8bc8723c86
-- title:
--   Reciprocity Large Level Statement
-- statement:
--   Definitions and structural lemmas for Reciprocity Large Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReciprocityLargeLevelStatement.lean

import Mathlib
import Definitions.hex_82.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReciprocityLargeLevel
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


