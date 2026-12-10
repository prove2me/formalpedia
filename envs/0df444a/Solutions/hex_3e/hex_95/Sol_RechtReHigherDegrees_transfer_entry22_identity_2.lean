-- Prove2me | solution 2 for RechtReHigherDegrees.transfer_entry22_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:31:44.203244+00:00
-- url     : https://prove2.me/submissions/bcbc9e49-be39-482b-ba67-1ff8a2c17644

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (n lam : Int) :
    n * (n - lam) - (lam - 1) * (n - 2) = (n - 1) * (n + 2 - 2 * lam) := by
  have hL : n * (n - lam) - (lam - 1) * (n - 2) = n * n - 2 * (n * lam) + n + 2 * lam - 2 := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    have c1 : lam * n = n * lam := Int.mul_comm lam n
    have c2 : lam * 2 = 2 * lam := Int.mul_comm lam 2
    omega
  have hR : (n - 1) * (n + 2 - 2 * lam) = n * n - 2 * (n * lam) + n + 2 * lam - 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.one_mul]
    have c1 : n * 2 = 2 * n := Int.mul_comm n 2
    have c2 : n * (2 * lam) = 2 * (n * lam) := Int.mul_left_comm n 2 lam
    omega
  omega
