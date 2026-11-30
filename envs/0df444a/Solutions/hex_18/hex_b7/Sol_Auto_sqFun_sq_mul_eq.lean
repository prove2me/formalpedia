-- Prove2me | solution 1 for Auto.sqFun_sq_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:33:44.696787+00:00
-- url     : https://prove2.me/submissions/c9e8e4a6-5285-4499-afed-d81845800451

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_26.hex_ca.Thm_Auto_sq_sqFun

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
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (n n' : Fin N) (x : α) :
    ((sqFun f x ^ 2 : ℝ) : ℂ) * (f n x * conj (f n' x))
      = ∑ m, f m x * f n x * conj (f m x * f n' x) := by
  have hm : ∀ m : Fin N, ((‖f m x‖ ^ 2 : ℝ) : ℂ) = f m x * conj (f m x) := by
    intro m
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [sq_sqFun, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hm m, map_mul]
  ring
end Auto
