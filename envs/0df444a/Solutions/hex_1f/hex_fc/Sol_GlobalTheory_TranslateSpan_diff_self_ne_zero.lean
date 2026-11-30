-- Prove2me | solution 1 for GlobalTheory.TranslateSpan.diff_self_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:49.760812+00:00
-- url     : https://prove2.me/submissions/3b1b13c7-3f69-4f34-bf69-4490a08bdaa0

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.TranslateSpan
namespace GlobalTheory.TranslateSpan
theorem _root_.solution (a r : ℂ) (p : ℂ[X]) (ha : a ≠ 0) (hr : r ≠ 0) (hp : p.natDegree ≠ 0) :
    diff a a r p ≠ 0 := by
  intro h
  have hx : ∀ x, p.eval (x + r) = p.eval x := by
    intro x
    have := congrArg (eval x) h
    simp only [diff, eval_sub, eval_mul, eval_C, taylor_eval, eval_zero] at this
    rw [← mul_sub, mul_eq_zero, sub_eq_zero] at this
    exact this.resolve_left ha
  have hn : ∀ n : ℕ, p.eval ((n : ℂ) * r) = p.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, ← hx (n * r)]; congr 1; push_cast; ring
  have hz : p - C (p.eval 0) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ) * r) ?_ ?_
    · intro m n hmn
      exact_mod_cast mul_right_cancel₀ hr hmn
    · intro n
      simp [hn n]
  apply hp
  rw [sub_eq_zero.1 hz, natDegree_C]
end GlobalTheory.TranslateSpan
