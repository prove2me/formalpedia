-- Prove2me | solution 1 for Formalism.L2.Th1.H.CharacterSumTripleLemmas.char_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:11:37.048142+00:00
-- url     : https://prove2.me/submissions/0b28656d-df0b-4e08-a6ba-003ebf31a1be

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Theorems.hex_20.hex_05.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_sum_shift
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_0e.hex_86.Thm_Formalism_L2_Th1_F_OperatorUThetaLemmas_altE_swap
import Theorems.hex_38.hex_a1.Thm_Formalism_L2_Th1_F_SemicharacterPairingLemmas_altE_add_left
import Theorems.hex_5e.hex_12.Thm_Formalism_L2_Th1_H_Inv_altE_add_left
import Theorems.hex_60.hex_5d.Thm_Formalism_L2_Th1_H_Inv_altE_swap
import Theorems.hex_84.hex_2c.Thm_Formalism_L2_Th1_H_Inv_exp_two_pi_int
import Theorems.hex_e6.hex_95.Thm_Formalism_L2_Th1_H_Inv_int_of_exp_two_pi
import Theorems.hex_44.hex_01.Thm_Formalism_L2_Th1_H_altE_swap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.CharacterSumTripleLemmas
open Formalism.L2.Th1.H.Inv
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Th1.H.CharacterSumTripleLemmas
theorem _root_.solution {H : Sesq V} (hH : IsHerm H) {M Λ : AddSubgroup V} (hΛ : IsSelfDual H Λ)
    {R : Finset V} (hR : IsReps M Λ R) {v : V}
    (hv : ∀ t ∈ Λ, t ∈ M → ∃ m : ℤ, altE H t v = (m : ℝ)) [Decidable (v ∈ Λ)] :
    ∑ x ∈ R, Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE H x v : ℂ))
      = if v ∈ Λ then (R.card : ℂ) else 0 := by
  have hΛ' : dualLat H Λ = Λ := hΛ
  by_cases hv1 : v ∈ Λ
  · rw [if_pos hv1, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x ∈ dualLat H Λ := by rw [hΛ']; exact hR.1 x hx
    obtain ⟨m, hm⟩ := hx' v hv1
    rw [hm, exp_two_pi_int]; simp
  · rw [if_neg hv1]
    have hv' : v ∉ dualLat H Λ := by rw [hΛ']; exact hv1
    have hex : ∃ x₀ ∈ Λ, ¬ ∃ m : ℤ, altE H v x₀ = (m : ℝ) := by
      by_contra hcon
      refine hv' fun x hx => ?_
      by_contra hm
      exact hcon ⟨x, hx, hm⟩
    obtain ⟨x₀, hx₀, hx₀n⟩ := hex
    set χ : V → ℂ := fun x => Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE H x v : ℂ)) with hχ
    have hadd : ∀ a b, χ (a + b) = χ a * χ b := by
      intro a b
      simp only [hχ, altE_add_left]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hone : ∀ t ∈ Λ, t ∈ M → χ t = 1 := by
      intro t ht htM
      obtain ⟨m, hm⟩ := hv t ht htM
      simp only [hχ]
      rw [hm, exp_two_pi_int]
    have hne : χ x₀ ≠ 1 := by
      intro hc
      obtain ⟨m, hm⟩ := int_of_exp_two_pi hc
      refine hx₀n ⟨-m, ?_⟩
      rw [Formalism.L2.Th1.H.Inv.altE_swap hH x₀ v, hm]; push_cast; ring
    have hsum : ∑ x ∈ R, χ (x + x₀) = ∑ x ∈ R, χ x :=
      sum_shift hR χ (fun x _ t ht htM => by rw [hadd, hone t ht htM, mul_one]) hx₀
    have hsum' : (∑ x ∈ R, χ x) * χ x₀ = ∑ x ∈ R, χ x := by
      rw [Finset.sum_mul, ← hsum]
      exact Finset.sum_congr rfl fun x _ => (hadd x x₀).symm
    have hz : (∑ x ∈ R, χ x) * (χ x₀ - 1) = 0 := by linear_combination hsum'
    rcases mul_eq_zero.mp hz with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hne
end Formalism.L2.Th1.H.CharacterSumTripleLemmas
