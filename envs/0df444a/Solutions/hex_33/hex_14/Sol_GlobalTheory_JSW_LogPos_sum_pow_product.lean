-- Prove2me | solution 1 for GlobalTheory.JSW.LogPos.sum_pow_product
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T21:49:06.866082+00:00
-- url     : https://prove2.me/submissions/f8196409-2c79-47fd-a831-39398bffe63e

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic

open Complex

set_option autoImplicit false

theorem solution (x : ℂ) (n : ℕ) (s t : Multiset ℂˣ) :
    ((s ×ˢ t).map fun p : ℂˣ × ℂˣ => ((p.1 : ℂ) * p.2 * x) ^ n).sum =
      x ^ n * (s.map fun b : ℂˣ => (b : ℂ) ^ n).sum * (t.map fun b : ℂˣ => (b : ℂ) ^ n).sum := by
  have hrow (a : ℂˣ) (u : Multiset ℂˣ) :
      (u.map fun b : ℂˣ => ((a : ℂ) * (b : ℂ) * x) ^ n).sum =
        x ^ n * (a : ℂ) ^ n * (u.map fun b : ℂˣ => (b : ℂ) ^ n).sum := by
    induction u using Multiset.induction_on
    · simp
    · rename_i b u ih
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      simp only [mul_pow] <;> ring
  induction s using Multiset.induction_on
  · have hz : (0 : Multiset ℂˣ) ×ˢ t = 0 := by
      first | rfl | apply Multiset.zero_product | exact?
    simp [hz]
  · rename_i a u ih
    have hc : Multiset.cons a u ×ˢ t = t.map (Prod.mk a) + (u ×ˢ t) := by
      first
      | apply Multiset.cons_product
      | apply Multiset.cons_bind
      | apply Multiset.cons_flatMap
      | simpa [Multiset.product, add_comm]
      | exact?
    simp only [hc, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Function.comp_def, Multiset.map_cons, Multiset.sum_cons]
    rw [hrow a t, ih] <;> ring
