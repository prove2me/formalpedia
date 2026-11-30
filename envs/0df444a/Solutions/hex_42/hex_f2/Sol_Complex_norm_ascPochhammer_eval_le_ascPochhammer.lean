-- Prove2me | solution 1 for Complex.norm_ascPochhammer_eval_le_ascPochhammer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:29.263058+00:00
-- url     : https://prove2.me/submissions/d14fb535-7324-4336-ab75-39a0d872b22c

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution (a : ℂ) (n : ℕ) {B : ℝ}
    (ha : ‖a‖ ≤ B) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, norm_mul, ascPochhammer_succ_eval]
    apply mul_le_mul ih
      ((norm_add_le a (n : ℂ)).trans (by simpa using add_le_add_right ha (n : ℝ)))
      (norm_nonneg _)
    exact (norm_nonneg _).trans ih
end Complex
