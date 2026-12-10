-- Prove2me | solution 1 for Airr_9SNABH.GaussianSteeringMultimode.RatQ.mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:21:19.09323+00:00
-- url     : https://prove2.me/submissions/a17912e6-8b55-4cec-b07b-209e48ca20f7

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem solution (a : RatQ) : a * 0 ≈ 0 := by
  change (a.num * 0) * (1 : Int) = 0 * ((a.den * 1 : Nat) : Int)
  simp
