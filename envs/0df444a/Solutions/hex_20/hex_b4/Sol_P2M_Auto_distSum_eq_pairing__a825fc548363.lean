-- Prove2me | solution 1 for P2M_Auto_distSum_eq_pairing__a825fc548363
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:36.440082+00:00
-- url     : https://prove2.me/submissions/2d7bb5f4-bfc5-44d7-8e94-6f66b98c6a63

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_9f.hex_f2.Thm_P2M_Auto_Distinct4_perm___a33b75a5ddbc
public import Theorems.hex_95.hex_f1.Thm_P2M_Auto_sum__swap___fc7b090b209c

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    distSum f x = ∑ i, ∑ j, ∑ k, ∑ l,
      if Distinct4 i j k l then symForm f i k x * symForm f j l x else 0 := by
  unfold distSum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum₃_swap₁₂ fun j k l ↦
    if Distinct4 i j k l then symForm f i j x * symForm f k l x else 0]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : Distinct4 i j k l
  · rw [if_pos h.perm₂₃, if_pos h]
  · rw [if_neg fun hc ↦ h hc.perm₂₃, if_neg h]
end Auto
