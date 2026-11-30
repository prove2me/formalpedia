-- Prove2me | solution 1 for PI.QnHermHaar.tATrans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:06:51.042003+00:00
-- url     : https://prove2.me/submissions/5d03e00b-eb3d-4943-a785-4476d60325b6

import Definitions.hex_a0.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_SumFourCommVersion
import Definitions.hex_ca.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_GeneralSecondMinorExpansion
import Theorems.hex_4a.hex_8e.Thm_PI_QnHermHaar_transfer_entry_zero_one
import Theorems.hex_4f.hex_fe.Thm_PI_QnHermHaar_transfer_entry_one_zero
import Theorems.hex_87.hex_65.Thm_P2M_PI_QnHermHaar_chatAlin__903b24350a7d
import Theorems.hex_68.hex_ad.Thm_PI_QnHermHaar_chatAlina
import Theorems.hex_f7.hex_11.Thm_PI_QnHermHaar_vecMulSingle
import Theorems.hex_bd.hex_d5.Thm_PI_QnHermHaar_mulVecSingle
import Theorems.hex_48.hex_57.Thm_PI_QnHermHaar_pull1
import Theorems.hex_2e.hex_b6.Thm_PI_QnHermHaar_transfer_entry_one_one
import Theorems.hex_78.hex_2f.Thm_PI_QnHermHaar_chat2Alin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset
noncomputable section
namespace PI.QnHermHaar
open Formalism.REAL Formalism.FourierDecayAlt.Q
private theorem measurePreserving_swap4 {A : Type*} [AddCommMonoid A] {m : ℕ} (g : Fin m → Fin m → Fin m → Fin m → A) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ c, ∑ d, ∑ a, ∑ b, g a b c d :=
  (pull1 _).trans (Finset.sum_congr rfl fun _ _ => pull1 _)
end PI.QnHermHaar
end
end

set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.QnHermHaar
open Formalism.REAL Formalism.FourierDecayAlt.Q
namespace PI.QnHermHaar
theorem _root_.solution (hCC : ContractionsCovariant) {A : Type} [Ring A] [Algebra ℂ A] {m : ℕ}
    (E : Fin m → Fin m → A) (Y Yb : Fin m → A) (x xb : Fin m → ℂ) (P Q : Matrix (Fin m) (Fin m) ℂ)
    (hGl : GlRel E) (hQP : Q * P = 1) (hPQ : P * Q = 1) (u : ℂ) (p q : Fin 2) :
    tA E Y Yb x xb u p q = tA (Econj E P Q) (vecC Q Y) (covC P Yb) (Q *ᵥ x) (xb ᵥ* P) u p q := by
  have h00 : tA E Y Yb x xb u 0 0 = tA (Econj E P Q) (vecC Q Y) (covC P Yb) (Q *ᵥ x) (xb ᵥ* P) u 0 0 :=
    (hCC A m E P Q hGl hQP hPQ u 0 0 0 0).1.symm
  have h01 : tA E Y Yb x xb u 0 1 = tA (Econj E P Q) (vecC Q Y) (covC P Yb) (Q *ᵥ x) (xb ᵥ* P) u 0 1 := by
    have key : ∀ l', chatA E (u - 1) x (Pi.single l' 1) =
        ∑ l, P l' l • chatA (Econj E P Q) (u - 1) (Q *ᵥ x) (Pi.single l 1) := by
      intro l'
      rw [← (hCC A m E P Q hGl hQP hPQ (u - 1) x x (Pi.single l' 1) (Pi.single l' 1)).2.1, chatAlinβ]
      try simp only [vecMulSingle]
    rw [transfer_entry_zero_one, transfer_entry_zero_one]
    congr 1
    simp only [key, covC, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    exact Finset.sum_comm
  have h10 : tA E Y Yb x xb u 1 0 = tA (Econj E P Q) (vecC Q Y) (covC P Yb) (Q *ᵥ x) (xb ᵥ* P) u 1 0 := by
    have key : ∀ p', chatA E u (Pi.single p' 1) xb =
        ∑ p, Q p p' • chatA (Econj E P Q) u (Pi.single p 1) (xb ᵥ* P) := by
      intro p'
      rw [← (hCC A m E P Q hGl hQP hPQ u (Pi.single p' 1) (Pi.single p' 1) xb xb).2.1, chatAlina]
      try simp only [mulVecSingle]
    rw [transfer_entry_one_zero, transfer_entry_one_zero]
    congr 1
    simp only [key, vecC, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    exact Finset.sum_comm
  have h11 : tA E Y Yb x xb u 1 1 = tA (Econj E P Q) (vecC Q Y) (covC P Yb) (Q *ᵥ x) (xb ᵥ* P) u 1 1 := by
    have key : ∀ l' p', chat2A E (u - 1) (Pi.single p' 1) x (Pi.single l' 1) xb =
        ∑ l, ∑ p, (P l' l * Q p p') •
          chat2A (Econj E P Q) (u - 1) (Pi.single p 1) (Q *ᵥ x) (Pi.single l 1) (xb ᵥ* P) := by
      intro l' p'
      rw [← (hCC A m E P Q hGl hQP hPQ (u - 1) (Pi.single p' 1) x (Pi.single l' 1) xb).2.2, chat2Alin]
      try simp only [vecMulSingle, mulVecSingle]
    rw [transfer_entry_one_one, transfer_entry_one_one]
    congr 1
    simp only [key, covC, vecC, Finset.mul_sum, Finset.sum_mul]
    simp only [smul_mul_assoc]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    refine (measurePreserving_swap4 _).trans ?_
    first
      | rfl
      | exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
  fin_cases p <;> fin_cases q
  exacts [h00, h01, h10, h11]
end PI.QnHermHaar
