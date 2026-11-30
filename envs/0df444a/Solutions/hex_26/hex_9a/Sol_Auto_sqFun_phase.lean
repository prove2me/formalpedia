-- Prove2me | solution 1 for Auto.sqFun_phase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:59:03.831542+00:00
-- url     : https://prove2.me/submissions/05f7d02a-e68a-43a5-a1db-f0824b70a67b

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (c : Fin N → ℂ) (hc : ∀ n, ‖c n‖ = 1)
    (x : α) : sqFun (fun n y ↦ c n * f n y) x = sqFun f x := by
  unfold sqFun
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, hc n, one_mul]
end Auto
