-- Prove2me | Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:26:34.16608+00:00
-- url     : https://prove2.me/theorems/49c7545f-95d1-5ecf-bb6b-b9a6c978c151
-- title:
--   Exists Divided Powers Split Augmentation Extension
-- statement:
--   Definitions and structural lemmas for Exists Divided Powers Split Augmentation Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
def th (δ : DividedPowers J) (ε : P →ₐ[B] B) (η : DividedPowers 𝔞) (n : ℕ) (x : P) : P :=
  ∑ p ∈ antidiagonal n, algebraMap B P (δ.dpow p.1 (ε x)) * η.dpow p.2 (x - algebraMap B P (ε x))
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}
end GlobalTheory.SplitDP


