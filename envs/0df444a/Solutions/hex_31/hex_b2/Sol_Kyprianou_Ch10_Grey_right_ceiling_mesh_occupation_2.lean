-- Prove2me | solution 2 for Kyprianou.Ch10.Grey.right_ceiling_mesh_occupation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T15:05:35.774482+00:00
-- url     : https://prove2.me/submissions/62e59cca-e1b2-4459-9fa5-975f56314985

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal


theorem solution (f : ℕ → ℝ≥0∞) (h : ℝ) (hh : 0 < h) (n : ℕ) :
    (∫⁻ s in Ioc (0 : ℝ) ((n : ℝ)*h), f ⌈s/h⌉₊ ∂volume) =
      ENNReal.ofReal h * ∑ i ∈ Finset.range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Ioc (0:ℝ) (((n+1:ℕ):ℝ)*h) = Ioc 0 ((n:ℝ)*h) ∪ Ioc ((n:ℝ)*h) (((n+1:ℕ):ℝ)*h) :=
      (Ioc_union_Ioc_eq_Ioc (by positivity) (by push_cast; nlinarith)).symm
    rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hc : ∀ s ∈ Ioc ((n:ℝ)*h) (((n+1:ℕ):ℝ)*h), f ⌈s/h⌉₊ = f (n+1) := by
      intro s hs
      congr 1
      rw [Nat.ceil_eq_iff (by omega)]
      simp only [Nat.add_sub_cancel]
      constructor
      · rw [lt_div_iff₀ hh]; exact hs.1
      · rw [div_le_iff₀ hh]; exact hs.2
    rw [setLIntegral_congr_fun measurableSet_Ioc hc, setLIntegral_const, Real.volume_Ioc, mul_comm]
    congr 2
    push_cast; ring

#print axioms solution
