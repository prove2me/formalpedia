-- Prove2me | solution 1 for BealCycle13.sign_reduction_x3ellr_pm_y4ellm_zpk
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:41:59.000981+00:00
-- url     : https://prove2.me/submissions/c6d7a747-4162-4dd4-a753-827a1cc4f5be

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem solution
    (x y z : Int) (ell r m k p : Nat) (hell_odd : ell % 2 = 1) (hp_odd : p % 2 = 1) :
    (x ^ (3 * ell * r) + y ^ (4 * ell * m) = z ^ (p * k) →
      (x ^ r) ^ (3 * ell) + (y ^ m) ^ (4 * ell) = (z ^ k) ^ p) ∧
    (x ^ (3 * ell * r) - y ^ (4 * ell * m) = z ^ (p * k) →
      (-(x ^ r)) ^ (3 * ell) + (y ^ m) ^ (4 * ell) = (-(z ^ k)) ^ p) := by
  have pow_mul_int : ∀ (a : Int) (u v : Nat), (a ^ v) ^ u = a ^ (u * v) := by
    intro a u v
    rw [← Int.pow_mul, Nat.mul_comm v u]
  have neg_odd_pow : ∀ (a : Int) (q : Nat), q % 2 = 1 → (-a) ^ q = -(a ^ q) := by
    intro a q hq
    have hq_eq : q = 2 * (q / 2) + 1 := by omega
    rw [hq_eq, Int.pow_succ, Int.pow_mul]
    have hsq : (-a) ^ 2 = a ^ 2 := by
      simp [Int.pow_succ, Int.neg_mul_neg]
    rw [hsq, ← Int.pow_mul, Int.pow_succ, Int.mul_neg]
  have h3ell_odd : (3 * ell) % 2 = 1 := by omega
  have hx : (x ^ r) ^ (3 * ell) = x ^ (3 * ell * r) := pow_mul_int x (3 * ell) r
  have hy : (y ^ m) ^ (4 * ell) = y ^ (4 * ell * m) := pow_mul_int y (4 * ell) m
  have hz : (z ^ k) ^ p = z ^ (p * k) := pow_mul_int z p k
  refine ⟨?_, ?_⟩
  · intro h
    rw [hx, hy, hz]; exact h
  · intro h
    rw [neg_odd_pow (x ^ r) (3 * ell) h3ell_odd,
        neg_odd_pow (z ^ k) p hp_odd,
        hx, hy, hz]
    omega
