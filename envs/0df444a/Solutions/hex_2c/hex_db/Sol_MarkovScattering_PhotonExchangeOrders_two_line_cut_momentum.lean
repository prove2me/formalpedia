-- Prove2me | solution 1 for MarkovScattering.PhotonExchangeOrders.two_line_cut_momentum
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:24:53.766129+00:00
-- url     : https://prove2.me/submissions/512458d4-a5e8-4c09-8c92-2c4e8a5b5705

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
variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V]

theorem solution (q : ι → V) (pA pB : V) (A B : Finset ι) :
    (pA - ∑ i ∈ A, q i) + (pB + ∑ i ∈ B, q i) +
      ((∑ i ∈ A \ B, q i) - ∑ i ∈ B \ A, q i) = pA + pB := by
  have split (S T : Finset ι) :
      (∑ i ∈ S \ T, q i) + (∑ i ∈ S ∩ T, q i) = ∑ i ∈ S, q i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hsumA := split A B
  have hsumB := split B A
  rw [← hsumA, ← hsumB, Finset.inter_comm B A]
  abel
