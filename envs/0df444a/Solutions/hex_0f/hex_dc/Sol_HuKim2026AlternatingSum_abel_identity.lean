-- Prove2me | solution 1 for HuKim2026AlternatingSum.abel_identity
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:14:24.256369+00:00
-- url     : https://prove2.me/submissions/93e0ea01-3391-4d1b-b074-1b31c47159bd

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Theorems.hex_35.hex_c3.Thm_HuKim2026AlternatingSum_intertwine
import Theorems.hex_45.hex_7e.Thm_HuKim2026AlternatingSum_eps_eq_avgInv
import Theorems.hex_b7.hex_67.Thm_HuKim2026AlternatingSum_existsUnique_companion
import Mathlib

open Polynomial HuKim2026AlternatingSum

namespace HuKimAbelIdentityAux

theorem avgInv_avg (h : ℚ[X]) : avgInv (avg h) = h :=
  Polynomial.funext fun a => by rw [← eps_eq_avgInv, (intertwine a h 0).1]

theorem avgInv_add_shift (f : ℚ[X]) : avgInv f + shift (avgInv f) = C 2 * f := by
  obtain ⟨g, hg, -⟩ := existsUnique_companion f
  have hg' : g + shift g = C 2 * f := hg
  have h1 : avg g = f := by
    unfold avg
    rw [hg', ← mul_assoc, ← C_mul]
    norm_num
  have h2 : avgInv f = g := by rw [← h1, avgInv_avg]
  rw [h2]
  exact hg'

theorem summ (h : ℚ[X]) (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    Summable fun k : ℕ => (-1 : ℝ) ^ k * ((h.eval (k : ℚ) : ℚ) : ℝ) * z ^ k := by
  have hnorm : ‖(-z : ℝ)‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos hz0]; exact hz1
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr fun k => ?_
    rw [eval_add]; push_cast; ring
  | monomial n c =>
    have hs := (summable_pow_mul_geometric_of_norm_lt_one n hnorm).mul_left (c : ℝ)
    refine hs.congr fun k => ?_
    rw [eval_monomial, neg_pow]; push_cast; ring

end HuKimAbelIdentityAux

open HuKimAbelIdentityAux

theorem solution (f : ℚ[X]) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    2 * z * damped f z = z * damped (avgInv f) z + (((avgInv f).eval 0 : ℚ) : ℝ) -
      damped (avgInv f) z := by
  have hsf := (summ f z hz0 hz1).hasSum
  have hsg := (summ (avgInv f) z hz0 hz1).hasSum
  have hsg1 := (hasSum_nat_add_iff' 1).mpr hsg
  have hcomb := (hsg.mul_left z).sub hsg1
  have hd := hsf.mul_left (2 * z)
  have hfun : (fun k : ℕ => 2 * z * ((-1 : ℝ) ^ k * ((f.eval (k : ℚ) : ℚ) : ℝ) * z ^ k)) =
      fun k : ℕ => z * ((-1 : ℝ) ^ k * (((avgInv f).eval (k : ℚ) : ℚ) : ℝ) * z ^ k) -
        (-1 : ℝ) ^ (k + 1) * (((avgInv f).eval ((k + 1 : ℕ) : ℚ) : ℚ) : ℝ) * z ^ (k + 1) := by
    funext k
    have h1 := congrArg (Polynomial.eval (k : ℚ)) (avgInv_add_shift f)
    have h2 : f.eval (k : ℚ) =
        ((avgInv f).eval (k : ℚ) + (avgInv f).eval ((k + 1 : ℕ) : ℚ)) / 2 := by
      unfold shift at h1
      simp only [eval_add, eval_comp, eval_mul, eval_C, eval_X, eval_one] at h1
      push_cast
      linarith
    rw [h2]
    push_cast
    ring
  rw [hfun] at hd
  have huniq := hd.unique hcomb
  have h0 : (∑' k : ℕ, (-1 : ℝ) ^ k * ((f.eval (k : ℚ) : ℚ) : ℝ) * z ^ k) = damped f z := rfl
  have hg0 : (∑' k : ℕ, (-1 : ℝ) ^ k * (((avgInv f).eval (k : ℚ) : ℚ) : ℝ) * z ^ k)
      = damped (avgInv f) z := rfl
  rw [h0, hg0] at huniq
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, one_mul, mul_one] at huniq
  linarith
