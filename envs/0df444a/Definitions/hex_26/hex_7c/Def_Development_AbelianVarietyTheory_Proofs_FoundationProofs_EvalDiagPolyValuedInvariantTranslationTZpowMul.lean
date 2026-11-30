-- Prove2me | Definitions.hex_26.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalDiagPolyValuedInvariantTranslationTZpowMul
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalDiagPolyValuedInvariantTranslationTZpowMul
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:10:00.618667+00:00
-- url     : https://prove2.me/theorems/267c726c-cbfd-59c5-9e45-cf8a6102e8d2
-- title:
--   Eval Diag Poly Valued Invariant Translation TZpow Mul
-- statement:
--   Definitions and structural lemmas for Eval Diag Poly Valued Invariant Translation TZpow Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EvalDiagPolyValuedInvariantTranslationTZpowMul.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_88.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalPolyDegreeSlashAction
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
namespace GlobalTheory.HeckeFamilyMatrices
end GlobalTheory.HeckeFamilyMatrices


