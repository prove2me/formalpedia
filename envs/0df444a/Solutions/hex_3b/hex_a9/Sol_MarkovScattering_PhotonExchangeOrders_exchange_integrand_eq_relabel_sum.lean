-- Prove2me | solution 1 for MarkovScattering.PhotonExchangeOrders.exchange_integrand_eq_relabel_sum
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:24:53.708494+00:00
-- url     : https://prove2.me/submissions/eb54bdd6-0d84-4e0e-b7b7-2ca6d7d170ca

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

theorem solution [Field K] {n : ℕ}
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    (contract : U →ₗ[K] V →ₗ[K] W)
    (lineA : Equiv.Perm (Fin n) → U) (lineB : Equiv.Perm (Fin n) → V)
    (photon : Fin n → K) :
    ((n ! : K)⁻¹ * ∏ i, (photon i)⁻¹) • contract (∑ a, lineA a) (∑ b, lineB b) =
      ((n ! : K)⁻¹ * ∏ i, (photon i)⁻¹) •
        ∑ r, ∑ a, contract (lineA a) (lineB (a * r)) := by
  congr 1
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm]
  exact sum_order_pairs_by_relative_order fun a b => contract (lineA a) (lineB b)
