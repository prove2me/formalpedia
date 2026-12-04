-- Prove2me | Definitions.hex_30.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveRankEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveRankEmbedding
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:44:42.025154+00:00
-- url     : https://prove2.me/theorems/30496fa5-8ce2-53ef-918f-c2a6fd27eecb
-- title:
--   Injective Rank Embedding
-- statement:
--   Definitions and structural lemmas for Injective Rank Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveRankEmbedding.lean

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
noncomputable section
namespace GlobalTheory.CharPair
def leftInvVal (P Q R : ℕ) : Ix P Q × Ix R 0 → Mdl P Q
  | (Sum.inl a, Sum.inl c) => if (c : ℕ) = (a : ℕ) then 1 else 0
  | (Sum.inr b, Sum.inl c) => if hc : (c : ℕ) < P then X (⟨c, hc⟩, b) else 0
  | (_, Sum.inr _) => 0
end GlobalTheory.CharPair
end


