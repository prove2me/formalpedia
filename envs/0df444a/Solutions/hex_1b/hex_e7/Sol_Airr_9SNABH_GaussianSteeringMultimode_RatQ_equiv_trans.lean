-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.equiv_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:17:48.485814+00:00
-- url     : https://prove2.me/submissions/2c4d9f0c-0046-4859-af9b-896e982c72f8

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {x y z : RatQ} (h1 : x ≈ y) (h2 : y ≈ z) : x ≈ z := by
  unfold equiv at *
  have hd : (y.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt y.den_pos)
  have hmul : x.num * (z.den : Int) * (y.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    calc x.num * (z.den : Int) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (z.den : Int) (y.den : Int), ← Int.mul_assoc]
      _ = (y.num * (x.den : Int)) * (z.den : Int) := by rw [h1]
      _ = (y.num * (z.den : Int)) * (x.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
      _ = (z.num * (y.den : Int)) * (x.den : Int) := by rw [h2]
      _ = z.num * (x.den : Int) * (y.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hd hmul
