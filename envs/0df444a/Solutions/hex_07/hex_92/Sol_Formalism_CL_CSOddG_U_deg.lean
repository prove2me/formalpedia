-- Prove2me | solution 1 for Formalism.CL.CSOddG.U_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:05:21.587581+00:00
-- url     : https://prove2.me/submissions/1ee6a550-a8fb-450e-a4c1-4f77ec2040aa

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Theorems.hex_67.hex_6d.Thm_Formalism_CL_CSOddG_pQ_ne
import Theorems.hex_76.hex_1d.Thm_Formalism_CL_CSOddG_U_zero
import Theorems.hex_c6.hex_d8.Thm_Formalism_CL_CSOddG_U_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSOddG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSOddG
theorem _root_.solution (g : ℕ) : (U p g).natDegree ≤ p ^ g ∧ (U p g).coeff (p ^ g) = (p : ℚ_[p])⁻¹ := by
  induction g with
  | zero =>
    rw [U_zero, pow_zero]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (by simp), by simp⟩
  | succ g ih =>
    obtain ⟨h1, h2⟩ := ih
    have hp1 := hp.1.one_le
    have hdegpow : (U p g ^ (p - 1)).natDegree ≤ (p - 1) * p ^ g :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
    have hdegsub : (U p g - 1).natDegree ≤ p ^ g :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le h1 (by simp))
    have hsum : (p - 1) * p ^ g + p ^ g = p ^ (g + 1) := by
      rw [pow_succ, mul_comm (p ^ g) p]
      nth_rw 2 [← one_mul (p ^ g)]
      rw [← Nat.add_mul, Nat.sub_add_cancel hp1]
    constructor
    · rw [U_succ]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_mul_le).trans ?_
      refine (Nat.add_le_add_right ((Polynomial.natDegree_C_mul_le _ _).trans hdegpow) _).trans ?_
      exact (Nat.add_le_add_left hdegsub _).trans hsum.le
    · have hform : U p (g + 1) =
          Polynomial.C ((p : ℚ_[p]) ^ (p - 1)) * (U p g ^ p - U p g ^ (p - 1)) + 1 := by
        rw [U_succ]
        have : U p g ^ p = U p g ^ (p - 1) * U p g := by
          rw [← pow_succ, Nat.sub_add_cancel hp1]
        rw [this]; ring
      have hne : p ^ (g + 1) ≠ 0 := pow_ne_zero _ hp.1.ne_zero
      have hc1 : (U p g ^ p).coeff (p ^ (g + 1)) = ((p : ℚ_[p])⁻¹) ^ p := by
        rw [pow_succ', Polynomial.coeff_pow_of_natDegree_le h1, h2]
      have hc2 : (U p g ^ (p - 1)).coeff (p ^ (g + 1)) = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt hdegpow ?_
        rw [← hsum]
        have := pow_pos hp.1.pos g
        omega
      rw [hform, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hc1, hc2,
        Polynomial.coeff_one, if_neg hne, sub_zero, add_zero]
      have : ((p : ℚ_[p])⁻¹) ^ p = ((p : ℚ_[p])⁻¹) ^ (p - 1) * (p : ℚ_[p])⁻¹ := by
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      rw [this, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pQ_ne, one_pow, one_mul]
end Formalism.CL.CSOddG
