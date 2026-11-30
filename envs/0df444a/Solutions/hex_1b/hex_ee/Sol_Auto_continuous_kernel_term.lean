-- Prove2me | solution 1 for Auto.continuous_kernel_term
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:43:17.324132+00:00
-- url     : https://prove2.me/submissions/5d80f8bc-de43-49ba-b9cb-398fd7ffca88

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0a.hex_00.Thm_Auto_continuous_eZ
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel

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
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (x : α) (i j : Fin N) :
    Continuous fun θ : ℝ ↦ hilbertKernel N θ * (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
      (eZ ((i : ℤ) - (j : ℤ)) θ *
        (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)))).im) :=
  (continuous_hilbertKernel N).mul (continuous_const.mul
    (Complex.continuous_im.comp ((continuous_eZ _).mul continuous_const)))
end Auto
