-- Prove2me | solution 1 for Aliev2026.moment_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:04:31.071677+00:00
-- url     : https://prove2.me/submissions/10a81010-b681-438e-82cc-a6b0be8e0a5f

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib
open Aliev2026

theorem solution {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) {r : ℕ} (hr : r < n) :
    ∑ k, lagrangeWeight t k * t k ^ r = if r = 0 then 1 else 0 := by
  classical
  have hinj : Set.InjOn t (Finset.univ : Finset (Fin n)) := fun a _ b _ h => ht h
  have hdeg : (Polynomial.X ^ r : Polynomial ℝ).degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]; exact_mod_cast hr
  have key := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hinj hdeg)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finset_sum] at key
  simp only [Polynomial.eval_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis,
    Polynomial.eval_prod, Lagrange.basisDivisor, Polynomial.eval_sub, Polynomial.eval_X] at key
  have h0 : ((0 : ℝ) ^ r) = if r = 0 then 1 else 0 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · simp [Nat.pos_iff_ne_zero.mp h]
  rw [← h0, key]
  unfold lagrangeWeight
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have h1 : t j - t i ≠ 0 := sub_ne_zero.mpr (fun h => hji (ht h))
  have h2 : t i - t j ≠ 0 := sub_ne_zero.mpr (fun h => hji (ht h).symm)
  field_simp
  ring


