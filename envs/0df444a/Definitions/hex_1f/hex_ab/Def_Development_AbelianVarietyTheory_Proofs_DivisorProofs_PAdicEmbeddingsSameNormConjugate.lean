-- Prove2me | Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugate
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:13:48.814517+00:00
-- url     : https://prove2.me/theorems/1fab4f21-b6a0-4b53-80e3-2219cc1f58c5
-- title:
--   PAdic Embeddings Same Norm Conjugate
-- statement:
--   Definitions and structural lemmas for PAdic Embeddings Same Norm Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingsSameNormConjugate.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
noncomputable section
namespace GlobalTheory.CpAlgEmb
section Dense
variable {p : ℕ} [Fact p.Prime]
end Dense
end GlobalTheory.CpAlgEmb


