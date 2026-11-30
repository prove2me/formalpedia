-- Prove2me | solution 1 for Auto.sqFun_sq_mul_re_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:39:32.450001+00:00
-- url     : https://prove2.me/submissions/b13d6062-0a10-473c-ab45-16eb4718e3bf

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_18.hex_b7.Thm_Auto_sqFun_sq_mul_eq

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
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (w : ℂ) (n n' : Fin N) (x : α) :
    sqFun f x ^ 2 * (w * (f n x * conj (f n' x))).re
      = (w * ∑ m, f m x * f n x * conj (f m x * f n' x)).re := by
  rw [← sqFun_sq_mul_eq f n n' x, ← Complex.re_ofReal_mul]
  congr 1
  ring
end Auto
