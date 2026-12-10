-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.add_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:17:59.885649+00:00
-- url     : https://prove2.me/submissions/a91feeae-e1c9-401d-af8f-b05b95addf70

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {a b c d : RatQ} (h1 : a ≈ b) (h2 : c ≈ d) : a + c ≈ b + d := by
  change (a.num * c.den + c.num * a.den) * ((b.den * d.den : Nat) : Int) =
         (b.num * d.den + d.num * b.den) * ((a.den * c.den : Nat) : Int)
  unfold equiv at h1 h2
  simp only [Int.natCast_mul, Int.add_mul]
  have t1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int))
          = b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    calc a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int))
        = (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) := by rw [h1]
      _ = b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm (c.den : Int) (d.den : Int)]
  have t2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int))
          = d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    calc c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int))
        = (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm (b.den : Int) (d.den : Int)]
      _ = (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by rw [h2]
      _ = d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm (c.den : Int) (b.den : Int)]
  rw [t1, t2]
