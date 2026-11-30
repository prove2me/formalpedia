-- Prove2me | Definitions.hex_77.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTLevelOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTLevelOneStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:40:38.257196+00:00
-- url     : https://prove2.me/theorems/77737778-bfd1-47cd-be4b-58c8d5dc3175
-- title:
--   JTLevel One Statement
-- statement:
--   Definitions and structural lemmas for JTLevel One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JTLevelOneStatement.lean

import Mathlib
import Definitions.hex_44.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTLevelOne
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


