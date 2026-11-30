-- Prove2me | solution 1 for Auto.symForm_phaseFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:45:13.662475+00:00
-- url     : https://prove2.me/submissions/cc5aeb8b-cbe7-47b1-9642-0a5d77c9f405

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_b5.hex_64.Thm_Auto_conj_eZ
public import Theorems.hex_1f.hex_67.Thm_Auto_imForm_phaseFamily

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
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (i j : Fin N) (x : α) :
    symForm (phaseFamily f θ) i j x
      = -(((i : ℤ) - (j : ℤ)).sign : ℝ)
          * (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im := by
  unfold symForm
  rcases lt_trichotomy i j with h | h | h
  · have hs : ((i : ℤ) - (j : ℤ)).sign = -1 :=
      Int.sign_eq_neg_one_of_neg (by have := Fin.lt_def.mp h; omega)
    rw [if_pos h, imForm_phaseFamily, hs]
    push_cast
    ring
  · subst h
    rw [if_neg (lt_irrefl i), if_neg (lt_irrefl i), sub_self, Int.sign_zero]
    push_cast
    ring
  · have hs : ((i : ℤ) - (j : ℤ)).sign = 1 :=
      Int.sign_eq_one_of_pos (by have := Fin.lt_def.mp h; omega)
    rw [if_neg (asymm h), if_pos h, imForm_phaseFamily, hs]
    have hconj : (eZ ((j : ℤ) - (i : ℤ)) θ * (f j x * conj (f i x)))
        = conj (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))) := by
      rw [map_mul, conj_eZ, map_mul, Complex.conj_conj, neg_sub]
      ring
    rw [hconj, Complex.conj_im]
    push_cast
    ring
end Auto
