-- Prove2me | solution 1 for TwistedTorusDoubleLoopCore.bezout_c_lam0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:37:00.764728+00:00
-- url     : https://prove2.me/submissions/10801dbe-b7e3-427d-bdd6-30a90c0d1d41

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW
import Theorems.hex_31.hex_a8.Thm_TwistedTorusDoubleLoopCore_lam0OddOdd_formula

open TwistedTorusDoubleLoopCore

theorem solution (p r : Nat) :
    let q := 2 * p + 1
    let m := 2 * r + 1
    let c := q * q + q * m - 1
    m * c = 4 * lam0OddOdd p r + q := by
  dsimp only
  rw [lam0OddOdd_formula]
  let q := 2 * p + 1
  let m := 2 * r + 1
  change m * (q * q + q * m - 1) = (q + m) * (q * m - 1) + q
  have hqm1 : 1 ≤ q * m := by
    have hq : 1 ≤ q := by omega
    have hm : 1 ≤ m := by omega
    exact Nat.mul_pos hq hm
  have hc1 : 1 ≤ q * q + q * m := by omega
  have hLHS : m * (q * q + q * m - 1) + m = m * (q * q + q * m) := by
    calc m * (q * q + q * m - 1) + m
        = m * (q * q + q * m - 1) + m * 1 := by rw [Nat.mul_one]
      _ = m * (q * q + q * m - 1 + 1) := (Nat.mul_add m _ 1).symm
      _ = m * (q * q + q * m) := by rw [Nat.sub_add_cancel hc1]
  have hRHS : (q + m) * (q * m - 1) + q + m = (q + m) * (q * m) := by
    have hsub : (q + m) * (q * m - 1) + (q + m) = (q + m) * (q * m) := by
      calc (q + m) * (q * m - 1) + (q + m)
          = (q + m) * (q * m - 1) + (q + m) * 1 := by rw [Nat.mul_one]
        _ = (q + m) * (q * m - 1 + 1) := (Nat.mul_add (q + m) _ 1).symm
        _ = (q + m) * (q * m) := by rw [Nat.sub_add_cancel hqm1]
    omega
  have hEq : m * (q * q + q * m) = (q + m) * (q * m) := by
    calc m * (q * q + q * m)
        = m * (q * q) + m * (q * m) := Nat.mul_add m (q * q) (q * m)
      _ = q * (q * m) + m * (q * m) := by
            have t1 : m * (q * q) = q * (q * m) := by
              rw [Nat.mul_comm m (q * q), Nat.mul_assoc, Nat.mul_comm q m, ← Nat.mul_assoc]
            rw [t1]
      _ = (q + m) * (q * m) := (Nat.add_mul q m (q * m)).symm
  omega
