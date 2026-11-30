-- Prove2me | solution 1 for MarkovScattering.PhotonExchangeOrders.three_photon_exchange_six_orders
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:25:22.098535+00:00
-- url     : https://prove2.me/submissions/06da1e4b-0b2c-4ea5-bdc7-5bf28bd114f6

import Theorems.hex_19.hex_22.Thm_MarkovScattering_PhotonExchangeOrders_normalized_exchange_sum_eq_relative_orders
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

open MarkovScattering.PhotonExchangeOrders

theorem solution [Field K] [CharZero K]
    (F : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → K)
    (relabel : ∀ g a b, F (g * a) (g * b) = F a b) :
    (∑ a, ∑ b, F a b) / 6 = ∑ r, F 1 r := by
  simpa [Nat.factorial] using normalized_exchange_sum_eq_relative_orders F relabel
