-- Prove2me | Definitions.hex_fc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrime
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrime
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T14:06:00.825736+00:00
-- url     : https://prove2.me/theorems/fc8e8816-0f70-5afd-a416-1d89d1716bfa
-- title:
--   Exists Fixed Congr Ax Lemma Odd Prime
-- statement:
--   Definitions and structural lemmas for Exists Fixed Congr Ax Lemma Odd Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFixedCongrAxLemmaOddPrime.lean

import Mathlib
import Definitions.hex_92.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTLawAt
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_c6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsChooseSmallPadicValAxInductionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.AxSen
section Step
variable {K : Type} [Field K] {A : ValuationSubring K} {ϖ : K}
end Step
section Orbit
variable {K : Type} [Field K] [Algebra ℚ K] {A : ValuationSubring K}
def loss (p n : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1) ^ 2 * (1 - 1 / (p : ℚ) ^ Nat.log p n)
end Orbit
end GlobalTheory.AxSen


