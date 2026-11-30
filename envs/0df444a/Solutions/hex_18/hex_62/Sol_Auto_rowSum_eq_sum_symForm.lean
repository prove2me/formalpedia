-- Prove2me | solution 1 for Auto.rowSum_eq_sum_symForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:12:14.338935+00:00
-- url     : https://prove2.me/submissions/9cfb902a-b9c5-4360-8a2b-8c4247fc1287

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_ba.hex_6c.Thm_Auto_symForm_of_lt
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
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (i : Fin N) (x : α) :
    rowSum f i x = ∑ j, symForm f i j x := by
  rw [rowSum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j < i)
    (fun j ↦ symForm f i j x)]
  have h1 : ∀ j ∈ Finset.univ.filter (fun j ↦ j < i), symForm f i j x = imForm f j i x := by
    intro j hj
    have hji : j < i := (Finset.mem_filter.mp hj).2
    simp [symForm, asymm hji, hji]
  have h2 : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j < i), symForm f i j x)
      = ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), imForm f i j x := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos (not_lt.mpr h.le), if_pos h, symForm_of_lt f h]
    · subst h; simp
    · rw [if_neg (by simpa using h), if_neg (asymm h)]
  rw [h2, Finset.sum_congr rfl h1]
end Auto
