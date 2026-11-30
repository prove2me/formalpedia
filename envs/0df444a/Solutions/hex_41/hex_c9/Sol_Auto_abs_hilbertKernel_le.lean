-- Prove2me | solution 1 for Auto.abs_hilbertKernel_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:00:44.615807+00:00
-- url     : https://prove2.me/submissions/f9cfc7a6-0be3-495a-be4f-ef87792e321c

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
attribute [local simp] Auto.e_zero

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
namespace Auto
theorem _root_.solution (N : ℕ) (θ : ℝ) : |hilbertKernel N θ| ≤ 2 * N := by
  unfold hilbertKernel
  rw [abs_mul, abs_neg, abs_two]
  gcongr
  calc |∑ n ∈ Finset.Ico 1 N, Real.sin (2 * π * n * θ)|
      ≤ ∑ n ∈ Finset.Ico 1 N, |Real.sin (2 * π * n * θ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ico 1 N, (1 : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ Real.abs_sin_le_one _
    _ ≤ N := by simp [Nat.card_Ico]
end Auto
