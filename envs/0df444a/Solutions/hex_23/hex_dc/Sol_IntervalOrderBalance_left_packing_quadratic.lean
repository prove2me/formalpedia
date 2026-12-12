-- Prove2me | solution 1 for IntervalOrderBalance.left_packing_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:24:23.175459+00:00
-- url     : https://prove2.me/submissions/9bb63ee8-a0c2-474d-aa28-7bc7f0d0a6b5

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0
import Theorems.hex_92.hex_10.Thm_IntervalOrderBalance_left_packing_uv_identity

open IntervalOrderBalance

theorem solution (a0 P S : Int) (ha0 : 0 < a0) (hP : 0 ≤ P)
    (htan : ∀ m : Int, 0 ≤ m → 2 * m * P ≤ 2 * S + m * (m - 1) * a0) :
    P * (P + a0) ≤ 2 * a0 * S := by
  let q : Nat := P.toNat / a0.toNat
  let r : Nat := P.toNat % a0.toNat
  let m : Int := (q : Int) + 1
  have hq_nn : (0 : Int) ≤ (q : Int) := Int.natCast_nonneg q
  have hm_nn : 0 ≤ m := by omega
  have ha0_eq : (a0.toNat : Int) = a0 := by omega
  have hP_eq : (P.toNat : Int) = P := by omega
  have ha0_pos : 0 < a0.toNat := by omega
  have hr_lt : r < a0.toNat := Nat.mod_lt P.toNat ha0_pos
  have hdiv_nat : a0.toNat * q + r = P.toNat := Nat.div_add_mod P.toNat a0.toNat
  have hdiv : a0 * (q : Int) + (r : Int) = P := by
    have hcast : ((a0.toNat * q + r : Nat) : Int) = (P.toNat : Int) := by rw [hdiv_nat]
    rw [Int.natCast_add, Int.natCast_mul, ha0_eq, hP_eq] at hcast
    exact hcast
  have hma : m * a0 = a0 * (q : Int) + a0 := by
    dsimp only [m]
    rw [Int.add_mul, Int.one_mul, Int.mul_comm (q : Int) a0]
  have hu : 0 ≤ m * a0 - P := by omega
  have hv : 0 ≤ P + a0 - m * a0 := by omega
  have huv : 0 ≤ (m * a0 - P) * (P + a0 - m * a0) := Int.mul_nonneg hu hv
  have hid := left_packing_uv_identity a0 P m
  have hbase := htan m hm_nn
  have hmul : a0 * (2 * m * P) ≤ a0 * (2 * S + m * (m - 1) * a0) :=
    Int.mul_le_mul_of_nonneg_left hbase (Int.le_of_lt ha0)
  have eL : a0 * (2 * m * P) = 2 * m * a0 * P := by
    rw [← Int.mul_assoc, Int.mul_comm a0 (2 * m), Int.mul_assoc 2 m a0]
  have eR : a0 * (2 * S + m * (m - 1) * a0) = 2 * a0 * S + m * (m - 1) * a0 * a0 := by
    rw [Int.mul_add]
    have e1 : a0 * (2 * S) = 2 * a0 * S := by
      rw [← Int.mul_assoc, Int.mul_comm a0 2]
    have e2 : a0 * (m * (m - 1) * a0) = m * (m - 1) * a0 * a0 := by
      rw [Int.mul_comm]
    omega
  omega
