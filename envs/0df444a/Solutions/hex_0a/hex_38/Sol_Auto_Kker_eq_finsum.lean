-- Prove2me | solution 1 for Auto.Kker_eq_finsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:45:13.070522+00:00
-- url     : https://prove2.me/submissions/addb5fe2-9733-4c93-8eda-25292e87686f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_eb.hex_41.Thm_Auto_psiCoeff_eq_zero_of_notMem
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
namespace Auto
theorem _root_.solution (s : ℕ) (θ : ℝ) :
    Kker s θ = ∑ n ∈ Finset.Icc (⌊(2:ℝ) ^ s / 2⌋) (⌈(2:ℝ) ^ s * 2⌉),
      (psi (((2:ℝ)⁻¹) ^ s * n) : ℂ) * eZ n θ := by
  rw [Kker]
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [psiCoeff_eq_zero_of_notMem s (by simpa using hn), Complex.ofReal_zero, zero_mul]
end Auto
