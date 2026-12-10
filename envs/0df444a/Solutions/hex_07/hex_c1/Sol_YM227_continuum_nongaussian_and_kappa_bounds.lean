-- Prove2me | solution 1 for YM227.continuum_nongaussian_and_kappa_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:26:16.936913+00:00
-- url     : https://prove2.me/submissions/686c2c7e-f552-49bf-ac62-66eced7a569a

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem solution :
    (2 * 16 * 6 : Nat) * 3 = (1 * 9 * 8 : Nat) * 8 ∧
    (8 * (4 + 4) : Nat) < 3 * 22 ∧
    (13 : Nat) < 16 ∧
    (800 : Nat) < 10 * 81 ∧
    (4 : Nat) = 2 * 2 := by
  refine ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩
