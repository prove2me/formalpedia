-- Prove2me | Definitions.hex_b5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripEvalPolynomialDecayMulImRpow
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripEvalPolynomialDecayMulImRpow
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:56:47.059813+00:00
-- url     : https://prove2.me/theorems/b52f424a-96a2-50e0-ba8a-3d7a5b2078cc
-- title:
--   Strip Eval Polynomial Decay Mul Im Rpow
-- statement:
--   Definitions and structural lemmas for Strip Eval Polynomial Decay Mul Im Rpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StripEvalPolynomialDecayMulImRpow.lean

import Mathlib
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
namespace GlobalTheory.HeckeFamilyMatrices
open Filter Topology
end GlobalTheory.HeckeFamilyMatrices


