-- Prove2me | solution 1 for Auto.sum_integral_normSq_mul_normSq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:09:41.74285+00:00
-- url     : https://prove2.me/submissions/85d0f8c6-c867-4838-a017-927fb8e810a0

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_26.hex_ca.Thm_Auto_sq_sqFun
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_72.hex_48.Thm_Auto_integrable_normSq_mul_normSq
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    (∑ m : Fin N, ∑ j : Fin N, ∫ x, ‖f m x‖ ^ 2 * ‖f j x‖ ^ 2 ∂μ) = pow4S μ f := by
  have h1 : (∑ m : Fin N, ∑ j : Fin N, ∫ x, ‖f m x‖ ^ 2 * ‖f j x‖ ^ 2 ∂μ)
      = ∫ x, ∑ m : Fin N, ∑ j : Fin N, ‖f m x‖ ^ 2 * ‖f j x‖ ^ 2 ∂μ := by
    rw [integral_finsetSum _ (fun m _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_normSq_mul_normSq hf m j)]
    exact Finset.sum_congr rfl fun m _ ↦
      (integral_finsetSum _ fun j _ ↦ integrable_normSq_mul_normSq hf m j).symm
  rw [h1, pow4S]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only []
  rw [show (∑ m : Fin N, ∑ j : Fin N, ‖f m x‖ ^ 2 * ‖f j x‖ ^ 2)
      = (∑ m : Fin N, ‖f m x‖ ^ 2) ^ 2 from by rw [sq, Finset.sum_mul_sum], ← sq_sqFun]
  ring
end Auto
