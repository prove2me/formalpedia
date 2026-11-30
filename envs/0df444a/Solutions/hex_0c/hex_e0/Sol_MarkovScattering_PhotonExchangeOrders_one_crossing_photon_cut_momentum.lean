-- Prove2me | solution 1 for MarkovScattering.PhotonExchangeOrders.one_crossing_photon_cut_momentum
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T05:44:42.367024+00:00
-- url     : https://prove2.me/submissions/bb865054-4196-4372-b5eb-fb411ea56fca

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

theorem solution (q : ι → V) (pA pB : V) (S : Finset ι)
    (c : ι) (hc : c ∉ S) :
    (pA - ∑ i ∈ insert c S, q i) + (pB + ∑ i ∈ S, q i) + q c = pA + pB := by
  rw [Finset.sum_insert hc]
  abel
