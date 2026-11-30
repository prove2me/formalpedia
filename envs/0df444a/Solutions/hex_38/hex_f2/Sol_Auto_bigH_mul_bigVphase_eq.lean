-- Prove2me | solution 1 for Auto.bigH_mul_bigVphase_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:51:21.927744+00:00
-- url     : https://prove2.me/submissions/78908760-76f4-43c1-95f1-4fe7495e4cd9

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_b1.hex_47.Thm_Auto_sum_sum_symForm
public import Theorems.hex_0d.hex_67.Thm_Auto_symForm_phaseFamily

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
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (x : α) :
    bigH f x * bigVphase f θ x
      = ∑ i : Fin N, ∑ j : Fin N, -(((i : ℤ) - (j : ℤ)).sign : ℝ) *
          (eZ ((i : ℤ) - (j : ℤ)) θ *
            (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)))).im := by
  rw [bigVphase, bigV, ← sum_sum_symForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symForm_phaseFamily,
    show (eZ ((i : ℤ) - (j : ℤ)) θ * (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x))))
      = ((bigH f x : ℝ) : ℂ) * (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))) from
      by ring, Complex.im_ofReal_mul]
  ring
end Auto
