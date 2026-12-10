-- Prove2me | solution 1 for Immanant3CycleRG.reciprocal_linear_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:01:44.14418+00:00
-- url     : https://prove2.me/submissions/c6f500c2-0e10-4d05-8cf3-f61165741ba9

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (X D : Int) (hX : 0 ≤ X) (h2X : 2 * X ≤ D) :
    D * D ≤ (D - X) * (D + 2 * X) := by
  have hexp : (D - X) * (D + 2 * X) = D * D + X * (D - 2 * X) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_sub]
    have h1 : D * (2 * X) = 2 * (X * D) := by
      rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc, Int.mul_comm D X]
    have h2 : X * (2 * X) = 2 * (X * X) := by
      rw [← Int.mul_assoc, Int.mul_comm X 2, Int.mul_assoc]
    omega
  have hprod : 0 ≤ X * (D - 2 * X) := Int.mul_nonneg hX (by omega)
  omega
