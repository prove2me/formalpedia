-- Prove2me | solution 1 for Finsupp.exists_injOn_weight
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:29:33.305852+00:00
-- url     : https://prove2.me/submissions/cf810dc3-e853-4213-ba7e-63e7ea58c5be

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Finsupp.Weight

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
The substitution lemmas are from Tau Ceti. The separating weight below is
proved directly with positional notation for this finite-variable application.
-/



open scoped BigOperators

namespace Finsupp

private theorem positionalWeight_inj (b : ℕ) {n : ℕ} {x y : Fin n → ℕ}
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (h : (∑ i : Fin n, b ^ i.val * x i) = ∑ i : Fin n, b ^ i.val * y i) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim x y
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
      pow_succ', mul_assoc, ← Finset.mul_sum] at h
    have hz := congrArg (fun t => t % b) h
    have hxy : x 0 = y 0 := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0),
        Nat.mod_eq_of_lt (hy 0)] using hz
    rw [hxy] at h
    have ht := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (hx 0)) (Nat.add_left_cancel h)
    have he := ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (fun i => hx i.succ) (fun i => hy i.succ) ht
    funext i
    exact Fin.cases hxy (congrFun he) i

theorem _root_.solution {n : ℕ} (T : Finset (Fin n →₀ ℕ)) :
    ∃ e : Fin n → ℕ, Set.InjOn (weight e) (T : Set (Fin n →₀ ℕ)) := by
  classical
  let B := T.sup (fun d => Finset.univ.sup fun i => d i) + 1
  refine ⟨fun i => B ^ i.val, fun d hd a ha h => ?_⟩
  have hlt (p : Fin n →₀ ℕ) (hp : p ∈ T) (i : Fin n) : p i < B := by
    have hi : p i ≤ Finset.univ.sup (fun j => p j) := Finset.le_sup (Finset.mem_univ i)
    have ht : Finset.univ.sup (fun j => p j) ≤ T.sup (fun q => Finset.univ.sup fun j => q j) :=
      Finset.le_sup (f := fun q : Fin n →₀ ℕ => Finset.univ.sup fun j => q j) hp
    exact lt_of_le_of_lt (hi.trans ht) (Nat.lt_succ_self _)
  have he := positionalWeight_inj B (hlt d hd) (hlt a ha) (by
    simp only [weight_apply, smul_eq_mul] at h
    rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)] at h
    simpa only [mul_comm] using h)
  exact Finsupp.ext (congrFun he)

end Finsupp

namespace MvPolynomial

open Finsupp

variable {R σ : Type*} [CommSemiring R]





end MvPolynomial

end
