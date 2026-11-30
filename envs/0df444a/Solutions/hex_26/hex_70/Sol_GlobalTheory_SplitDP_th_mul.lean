-- Prove2me | solution 1 for GlobalTheory.SplitDP.th_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:49:50.387797+00:00
-- url     : https://prove2.me/submissions/6b08d6f5-0e25-444a-9e54-d30527209860

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_0c.hex_0e.Thm_GlobalTheory_SplitDP_sub_mem_aug
import Theorems.hex_93.hex_03.Thm_GlobalTheory_SplitDP_th_add
import Theorems.hex_ee.hex_89.Thm_GlobalTheory_SplitDP_th_mul_dpow
import Theorems.hex_4c.hex_23.Thm_GlobalTheory_SplitDP_th_mul_alg
import Theorems.hex_72.hex_2d.Thm_GlobalTheory_SplitDP_th_mul_aug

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
open GlobalTheory GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}
namespace GlobalTheory.SplitDP
theorem _root_.solution (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) (n : ℕ) (c x : P) (hx : x ∈ J.map (algebraMap B P) ⊔ 𝔞) :
    th δ ε η n (c * x) = c ^ n * th δ ε η n x := by
  obtain ⟨β, q, hq, rfl⟩ : ∃ β q, q ∈ 𝔞 ∧ c = algebraMap B P β + q :=
    ⟨ε c, _, sub_mem_aug h𝔞 c, by ring⟩
  have h1 : algebraMap B P β * x ∈ J.map (algebraMap B P) ⊔ 𝔞 := Ideal.mul_mem_left _ _ hx
  have h2 : q * x ∈ J.map (algebraMap B P) ⊔ 𝔞 := Ideal.mul_mem_left _ _ hx
  rw [add_mul, th_add h𝔞 n _ h1 _ h2, (Commute.all _ _).add_pow', sum_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [th_mul_alg h𝔞 _ _ _ hx, th_mul_aug h𝔞 _ hq _ hx, nsmul_eq_mul]
  calc algebraMap B P β ^ p.1 * th δ ε η p.1 x * (q ^ p.2 * th δ ε η p.2 x)
      = algebraMap B P β ^ p.1 * q ^ p.2 * (th δ ε η p.1 x * th δ ε η p.2 x) := by ring
    _ = _ := by rw [th_mul_dpow h𝔞 _ _ _ hx, hp]; ring
end GlobalTheory.SplitDP
