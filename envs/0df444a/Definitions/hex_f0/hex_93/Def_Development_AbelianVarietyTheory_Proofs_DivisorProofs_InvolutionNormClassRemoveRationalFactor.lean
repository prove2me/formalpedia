-- Prove2me | Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvolutionNormClassRemoveRationalFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvolutionNormClassRemoveRationalFactor
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:29:51.031386+00:00
-- url     : https://prove2.me/theorems/f093169f-5888-5e03-9c19-e94d409c2ffa
-- title:
--   Involution Norm Class Remove Rational Factor
-- statement:
--   Definitions and structural lemmas for Involution Norm Class Remove Rational Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvolutionNormClassRemoveRationalFactor.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
namespace GlobalTheory.RatRed
def LUnit (ℓ : ℕ) (r : ℚ) : Prop :=
  ∃ N : ℕ, ¬ ℓ ∣ N ∧ (∃ m : ℤ, (N : ℚ) * r = m) ∧ ∃ m : ℤ, (N : ℚ) * r⁻¹ = m
end GlobalTheory.RatRed


