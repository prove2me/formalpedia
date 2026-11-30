-- Prove2me | solution 1 for Auto.neg_sign_mul_psi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:16:58.085734+00:00
-- url     : https://prove2.me/submissions/5686ba6c-0434-4709-9a7e-704e04256f5f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory Set
open scoped ContDiff
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]
namespace Auto
theorem _root_.solution {s : ℕ} (i j : ℤ) :
    -((((i - j).sign : ℝ)) : ℂ) * ((psi (((2:ℝ)⁻¹) ^ s * ((j : ℝ) - (i : ℝ))) : ℝ) : ℂ)
      = ((psi (((2:ℝ)⁻¹) ^ s * ((j : ℝ) - (i : ℝ))) : ℝ) : ℂ) := by
  have hpow : (0:ℝ) < ((2:ℝ)⁻¹) ^ s := by positivity
  rcases lt_trichotomy i j with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]
    push_cast
    ring
  · subst h
    have hz : psi (((2:ℝ)⁻¹) ^ s * ((i : ℝ) - (i : ℝ))) = 0 := by
      refine psi_eq_zero_of_lt_half ?_
      rw [sub_self, mul_zero]
      norm_num
    rw [hz]
    simp
  · have hz : psi (((2:ℝ)⁻¹) ^ s * ((j : ℝ) - (i : ℝ))) = 0 := by
      refine psi_eq_zero_of_lt_half ?_
      have hlt : (j : ℝ) - (i : ℝ) < 0 := by
        have : (j : ℝ) < (i : ℝ) := by exact_mod_cast h
        linarith
      nlinarith [hpow]
    rw [hz]
    simp
end Auto
