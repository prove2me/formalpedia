-- Prove2me | solution 1 for MarkovScattering.PhotonExchangeOrders.normalized_exchange_sum_eq_relative_orders
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:24:53.736259+00:00
-- url     : https://prove2.me/submissions/d0f08050-326e-4107-9e5e-b76528394771

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators Nat

variable {K G : Type*}

private theorem sum_order_pairs_by_relative_order [Group G] [Fintype G] [AddCommMonoid K]
    (F : G → G → K) :
    (∑ a, ∑ b, F a b) = ∑ r, ∑ a, F a (a * r) := by
  classical
  calc
    (∑ a, ∑ b, F a b) = ∑ a, ∑ r, F a (a * r) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Fintype.sum_equiv (Equiv.mulLeft a).symm _ _ (by
        intro b
        simp)
    _ = ∑ r, ∑ a, F a (a * r) := Finset.sum_comm

theorem solution [Field K] [CharZero K]
    {n : ℕ} (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → K)
    (relabel : ∀ g a b, F (g * a) (g * b) = F a b) :
    (∑ a, ∑ b, F a b) / (n ! : K) = ∑ r, F 1 r := by
  classical
  have h (a r : Equiv.Perm (Fin n)) : F a (a * r) = F 1 r := by
    simpa only [mul_one] using relabel a 1 r
  rw [sum_order_pairs_by_relative_order]
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
