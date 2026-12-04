-- Prove2me | Definitions.hex_3e.hex_59.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PairCheckThreeTwo
-- name    : Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PairCheckThreeTwo
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:12:18.669201+00:00
-- url     : https://prove2.me/theorems/3e59935d-3dd4-5033-bebf-3c4947a51910
-- title:
--   Pair Check Three Two
-- statement:
--   Definitions and structural lemmas for Pair Check Three Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PairCheckThreeTwo.lean

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_38.hex_78.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinFld
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
namespace UpperTheory.Zero.LLC.CharacterSumPairs
def Reg (g n N t : ℕ) : Prop :=
  ∀ i < n, ∀ j < n, (t * g ^ i) % N = (t * g ^ j) % N → i = j
def Cl (g n N e t : ℕ) : Prop :=
  ∀ i < n, ∃ j < n, (t * g ^ i + e) % N = (t * g ^ j) % N
instance (g n N t : ℕ) : Decidable (Reg g n N t) := by
  unfold Reg
  infer_instance
instance (g n N e t : ℕ) : Decidable (Cl g n N e t) := by
  unfold Cl
  infer_instance
def Pair (g n N e t t' : ℕ) : Prop :=
  (Reg g n N t ∧ Cl g n N e t) → (Reg g n N t' ∧ Cl g n N e t') → ∃ j < n, t' % N = (t * g ^ j) % N
instance (g n N e t t' : ℕ) : Decidable (Pair g n N e t t') := by
  unfold Pair
  infer_instance
section
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]
end
end UpperTheory.Zero.LLC.CharacterSumPairs


