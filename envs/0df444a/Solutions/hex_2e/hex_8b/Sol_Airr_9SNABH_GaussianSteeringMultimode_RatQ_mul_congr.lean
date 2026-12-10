-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.mul_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:18:16.82857+00:00
-- url     : https://prove2.me/submissions/701d5733-736a-496b-924d-1c46c3704abd

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution {a b c d : RatQ} (h1 : a ≈ b) (h2 : c ≈ d) : a * c ≈ b * d := by
  change (a.num * c.num) * ((b.den * d.den : Nat) : Int) =
         (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  unfold equiv at h1 h2
  simp only [Int.natCast_mul]
  calc a.num * c.num * ((b.den : Int) * (d.den : Int))
      = (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by rw [h1, h2]
    _ = b.num * d.num * ((a.den : Int) * (c.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
