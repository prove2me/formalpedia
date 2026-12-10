-- Prove2me | solution 1 for SinkhornTropicalCore.sinkhorn_2x2_birkhoff_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:10:09.752494+00:00
-- url     : https://prove2.me/submissions/2ea80d16-c64b-41c4-a3fb-640f4f77825d

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (den num : Int) :
    (den + num) * (den + num) - (den - num) * (den - num) = 4 * den * num := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm num den]
  have h4 : 4 * den * num = 4 * (den * num) := Int.mul_assoc 4 den num
  rw [h4]; omega
