-- Prove2me | solution 1 for SchattenCrouzeix.schwarz_pick_regime_b_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:46:17.02372+00:00
-- url     : https://prove2.me/submissions/f90e008a-3c5a-452b-a51c-4846d14c3c64

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem solution (x y rho : Int) :
    (x * x + y * y) * (1 - rho * rho) -
      (x * x + y * y - rho * rho * (1 + x * x * (y * y))) =
    rho * rho * (1 - x * x) * (1 - y * y) := by
  have h1 : (x * x + y * y) * (1 - rho * rho) =
      x * x + y * y - rho * rho * (x * x) - rho * rho * (y * y) := by
    rw [Int.mul_sub, Int.mul_one, Int.add_mul]
    have e1 : x * x * (rho * rho) = rho * rho * (x * x) := Int.mul_comm _ _
    have e2 : y * y * (rho * rho) = rho * rho * (y * y) := Int.mul_comm _ _
    rw [e1, e2]
    omega
  have h2 : rho * rho * (1 - x * x) * (1 - y * y) =
      rho * rho * (1 + x * x * (y * y)) - rho * rho * (x * x) - rho * rho * (y * y) := by
    rw [Int.mul_assoc]
    have hprod : (1 - x * x) * (1 - y * y) = 1 - x * x - y * y + x * x * (y * y) := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
      omega
    rw [hprod, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_one]
    omega
  rw [h1, h2]
  omega
