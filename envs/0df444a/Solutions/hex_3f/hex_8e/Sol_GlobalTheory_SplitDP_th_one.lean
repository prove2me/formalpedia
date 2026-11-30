-- Prove2me | solution 1 for GlobalTheory.SplitDP.th_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:26:57.146631+00:00
-- url     : https://prove2.me/submissions/f402d9af-deff-471d-9f07-48fc1b693708

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_0c.hex_0e.Thm_GlobalTheory_SplitDP_sub_mem_aug
import Theorems.hex_61.hex_5c.Thm_GlobalTheory_SplitDP_mem_ext_iff
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}
namespace GlobalTheory.SplitDP
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) (x : P) (hx : x ∈ J.map (algebraMap B P) ⊔ 𝔞) :
    th δ ε η 1 x = x := by
  rw [mem_ext_iff h𝔞] at hx
  simp [th, Finset.Nat.antidiagonal_succ, δ.dpow_zero hx, δ.dpow_one hx, η.dpow_zero (sub_mem_aug h𝔞 x),
    η.dpow_one (sub_mem_aug h𝔞 x)]
end GlobalTheory.SplitDP
