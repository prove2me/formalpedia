-- Prove2me | solution 1 for Auto.imForm_quartic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:03:26.661468+00:00
-- url     : https://prove2.me/submissions/b6ee469f-3274-486b-a6ef-4b3ea354829a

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
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (i j k l : Fin N) (x : α) :
    imForm f i j x * imForm f k l x + imForm f i k x * imForm f j l x
        + imForm f i l x * imForm f j k x
      = (f i x * f l x * conj (f j x * f k x)
          - f i x * f j x * conj (f k x * f l x)).re := by
  unfold imForm
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re]
  ring
end Auto
