-- Prove2me | Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
-- name    : RNotes_PartI_Chapter02_QPochRLemmas
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:28:51.492808+00:00
-- url     : https://prove2.me/theorems/cbff511a-cffd-4677-9120-159524a4761f
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.QPochRLemmas
-- statement:
--   Support module `RNotes.PartI.Chapter02.QPochRLemmas` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.QPochRLemmas of the rnote repository at 163a232e.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 2: elementary facts about the real `(a;q)_∞`

Convergence, positivity, the even/odd splitting and Euler's identity
`(-q;q)_∞ (q;q^2)_∞ = 1` (2.5.4) for the real product `qPochR`.
-/

namespace RNotes.PartI.Chapter02

open Filter

theorem summable_abs_mul_pow (a q : ℝ) (hq : |q| < 1) :
    Summable (fun n : ℕ => |a * q ^ n|) := by
  have hg : Summable (fun n : ℕ => |q| ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg q) hq
  refine (hg.mul_left |a|).congr ?_
  intro n
  simp [abs_mul, abs_pow]

theorem qPochR_multipliable (a q : ℝ) (hq : |q| < 1) :
    Multipliable (fun n : ℕ => 1 - a * q ^ n) := by
  have h : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    simpa [Real.norm_eq_abs, abs_neg] using summable_abs_mul_pow a q hq
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable h

theorem qPochR_pos (a q : ℝ) (ha : |a| < 1) (hq : |q| < 1) : 0 < qPochR a q := by
  have hfac : ∀ n : ℕ, 0 < 1 - a * q ^ n := by
    intro n
    have h1 : |a * q ^ n| < 1 := by
      rw [abs_mul, abs_pow]
      calc |a| * |q| ^ n ≤ |a| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg q) hq.le) (abs_nonneg a)
        _ < 1 := by simpa using ha
    have := (abs_lt.mp h1).2
    linarith
  have hs : Summable (fun n : ℕ => Real.log (1 + -(a * q ^ n))) := by
    apply Real.summable_log_one_add_of_summable
    have := summable_abs_mul_pow a q hq
    exact (this.of_abs).neg
  rw [qPochR, ← Real.rexp_tsum_eq_tprod hfac (by simpa [sub_eq_add_neg] using hs)]
  exact Real.exp_pos _

theorem qPochR_ne_zero (a q : ℝ) (ha : |a| < 1) (hq : |q| < 1) : qPochR a q ≠ 0 :=
  (qPochR_pos a q ha hq).ne'

/-- `(x;x)_∞ = (x;x^2)_∞ (x^2;x^2)_∞`. -/
theorem qPochR_self_even_odd (x : ℝ) (hx : |x| < 1) :
    qPochR x x = qPochR x (x ^ 2) * qPochR (x ^ 2) (x ^ 2) := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have he : Multipliable (fun k : ℕ => 1 - x * x ^ (2 * k)) := by
    refine (qPochR_multipliable x (x ^ 2) hx2).congr ?_
    intro k; ring
  have ho : Multipliable (fun k : ℕ => 1 - x * x ^ (2 * k + 1)) := by
    refine (qPochR_multipliable (x ^ 2) (x ^ 2) hx2).congr ?_
    intro k; ring
  have heq : (∏' k : ℕ, (1 - x * (x ^ 2) ^ k)) = ∏' k : ℕ, (1 - x * x ^ (2 * k)) := by
    apply tprod_congr; intro k; ring
  have hoq : (∏' k : ℕ, (1 - x ^ 2 * (x ^ 2) ^ k)) = ∏' k : ℕ, (1 - x * x ^ (2 * k + 1)) := by
    apply tprod_congr; intro k; ring
  have hsplit := tprod_even_mul_odd (f := fun n : ℕ => 1 - x * x ^ n) he ho
  simp only [qPochR]
  rw [heq, hoq, hsplit]

/-- `(-x;x)_∞ (x;x)_∞ = (x^2;x^2)_∞`. -/
theorem qPochR_neg_mul_self (x : ℝ) (hx : |x| < 1) :
    qPochR (-x) x * qPochR x x = qPochR (x ^ 2) (x ^ 2) := by
  rw [qPochR, qPochR, qPochR,
    ← (qPochR_multipliable (-x) x hx).tprod_mul (qPochR_multipliable x x hx)]
  apply tprod_congr; intro k; ring

/-- Euler's identity (2.5.4): `(-x;x)_∞ (x;x^2)_∞ = 1`. -/
theorem qPochR_euler (x : ℝ) (hx : |x| < 1) :
    qPochR (-x) x * qPochR x (x ^ 2) = 1 := by
  have hx2 : |x ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
  have h1 := qPochR_neg_mul_self x hx
  rw [qPochR_self_even_odd x hx] at h1
  have hB := qPochR_ne_zero (x ^ 2) (x ^ 2) hx2 hx2
  have : (qPochR (-x) x * qPochR x (x ^ 2) - 1) * qPochR (x ^ 2) (x ^ 2) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hB

end RNotes.PartI.Chapter02


