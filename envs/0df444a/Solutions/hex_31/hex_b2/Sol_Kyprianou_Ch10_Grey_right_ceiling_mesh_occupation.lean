-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.right_ceiling_mesh_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:47:02.61065+00:00
-- url     : https://prove2.me/submissions/ee21946b-5dec-450e-9c43-0d09aba817c9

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
    let a := (n : ℝ)*h
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hh.le
    have hEnd : ((n+1 : ℕ) : ℝ)*h = a+h := by push_cast; dsimp [a]; ring
    have hCell : (∫⁻ s in Ioc a (a+h), f ⌈s/h⌉₊ ∂volume) =
        ENNReal.ofReal h * f (n+1) := by
      calc
        _ = ∫⁻ _ in Ioc a (a+h), f (n+1) ∂volume := by
          apply setLIntegral_congr_fun measurableSet_Ioc
          intro s hs
          apply congrArg f
          change s/h ∈ (Nat.ceil : ℝ → ℕ) ⁻¹' {n+1}
          rw [Nat.preimage_ceil_of_ne_zero (Nat.succ_ne_zero n)]
          constructor
          · exact (lt_div_iff₀ hh).2 hs.1
          · apply (div_le_iff₀ hh).2
            change s ≤ ((n+1 : ℕ) : ℝ)*h
            rw [hEnd]
            exact hs.2
        _ = _ := by
          simp [lintegral_const, Real.volume_Ioc, mul_comm]
    rw [hEnd, ← Ioc_union_Ioc_eq_Ioc ha (le_add_of_nonneg_right hh.le),
      lintegral_union measurableSet_Ioc (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2)]
    change (∫⁻ s in Ioc 0 ((n : ℝ)*h), f ⌈s/h⌉₊ ∂volume) +
      (∫⁻ s in Ioc a (a+h), f ⌈s/h⌉₊ ∂volume) = _
    rw [ih, hCell, Finset.sum_range_succ, mul_add]
