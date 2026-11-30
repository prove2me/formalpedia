-- Prove2me | solution 1 for GlobalTheory.SplitDP.th_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:35:04.541982+00:00
-- url     : https://prove2.me/submissions/c859a599-c24d-4419-a2be-cfebc23f29da

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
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
theorem _root_.solution (j : B) (n : ℕ) : th δ ε η n (algebraMap B P j) = algebraMap B P (δ.dpow n j) := by
  simp only [th, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [sum_eq_single (n, 0)]
  · rw [η.dpow_zero 𝔞.zero_mem, mul_one]
  · intro p hp hne
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have : p.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simp only; omega) h)
    rw [η.dpow_eval_zero this, mul_zero]
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (add_zero n)) h
end GlobalTheory.SplitDP
