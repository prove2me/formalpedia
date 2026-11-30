-- Prove2me | Definitions.hex_c6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:36:22.057307+00:00
-- url     : https://prove2.me/theorems/c662a06e-0f65-4f30-bec0-398dc987678c
-- title:
--   Ge Nat Cast Iff
-- statement:
--   Definitions and structural lemmas for Ge Nat Cast Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeNatCastIff.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.AxSen
variable {K : Type} [Field K]
def Ge (A : ValuationSubring K) (ϖ w : K) (q : ℚ) : Prop :=
  ∀ (a : ℤ) (b : ℕ), 0 < b → (a : ℚ) ≤ q * b → A.valuation w ^ b ≤ A.valuation ϖ ^ a
variable {A : ValuationSubring K} {ϖ : K}
end GlobalTheory.AxSen


