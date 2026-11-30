-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.internal_faces_double_sum_cancel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:15.126595+00:00
-- url     : https://prove2.me/submissions/ea699153-12b4-4052-8241-ea6a93b16f18

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Theorems.hex_ff.hex_62.Thm_SphereOddDegree_AffineBarycentricSubdivision_internal_faces_cancel_for_index

set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    {ιx α M : Type} [Fintype ιx] [Fintype α] [DecidableEq α] [AddCommGroup M]
    (swapFor : ιx → α → α)
    (hswap_invol : ∀ i, Function.Involutive (swapFor i))
    (hswap_ne : ∀ i a, swapFor i a ≠ a)
    (T : α → ιx → M)
    (hpair : ∀ i a, T (swapFor i a) i = - T a i) :
    (∑ a : α, ∑ i : ιx, T a i) = 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  exact internal_faces_cancel_for_index
    (swapFor i) (hswap_invol i) (hswap_ne i) (fun a => T a i) (hpair i)
end SphereOddDegree.AffineBarycentricSubdivision
