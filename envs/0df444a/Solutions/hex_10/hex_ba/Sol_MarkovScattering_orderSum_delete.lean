-- Prove2me | solution 1 for MarkovScattering.orderSum_delete
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:15:04.127391+00:00
-- url     : https://prove2.me/submissions/73441c3e-1ddb-47f3-80ae-e3f8a71e83db

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Permutation
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings

open scoped BigOperators

namespace MarkovScattering

variable {V K : Type*} [DecidableEq V]

noncomputable section

variable [Field K]

end

end MarkovScattering

set_option autoImplicit false

open MarkovScattering
open scoped BigOperators
open MarkovScattering
variable {V K : Type*} [DecidableEq V]
noncomputable section
variable [Field K]
theorem solution (D : Finset V → K) (S : Finset V) (hS : S.Nonempty) :
    orderSum D S = (∑ a ∈ S, orderSum D (S.erase a)) / D S := by
  unfold orderSum
  rw [sum_orders_delete _ _ hS, div_eq_mul_inv, mul_comm _ ((D S)⁻¹), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hst := ((mem_orders (S.erase a) t).mp ht).2
  have hs : (a :: t).toFinset = S := by
    simpa [hst] using Finset.insert_erase ha
  rw [orderWeight, hs]
