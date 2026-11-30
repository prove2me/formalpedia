-- Prove2me | Definitions.hex_a7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WirtingerEichlerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_WirtingerEichlerStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:09.816183+00:00
-- url     : https://prove2.me/theorems/a7847d5c-5285-5a09-81ce-915ad74f91a3
-- title:
--   Wirtinger Eichler Statement
-- statement:
--   Definitions and structural lemmas for Wirtinger Eichler Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WirtingerEichlerStatement.lean

import Mathlib
import Definitions.hex_a3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WirtingerEichler
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold


