-- Prove2me | solution 1 for AutobidShopping.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:33:36.678622+00:00
-- url     : https://prove2.me/submissions/fbf17ef4-becc-434a-8670-265039383987

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium

open AutobidShopping Filter Topology
theorem solution {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (A : ℝ) (M : Mechanism) (α : Fin n → ℝ) (π : Alloc n m → ℝ)
    (hEq : IsAutobidEq v c A M α π) :
    ∑ i : Fin n, expPayment M c (uniformBids α v) π i ≤ expect π (welfare v c) := by
  classical
  calc
    _ ≤ ∑ i, expValue v c π i := Finset.sum_le_sum fun i _ => hEq.2.2.2.1 i
    _ = _ := by
      simp only [expValue, expect, welfare, Finset.mul_sum]
      exact Finset.sum_comm
