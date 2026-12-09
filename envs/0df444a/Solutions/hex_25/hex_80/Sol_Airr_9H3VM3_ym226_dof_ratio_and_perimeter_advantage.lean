-- Prove2me | solution 1 for Airr_9H3VM3.ym226_dof_ratio_and_perimeter_advantage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:59:47.416676+00:00
-- url     : https://prove2.me/submissions/6b354442-cc6a-4845-9593-19a90b5a9c0b

theorem solution :
    (11 < 16) ∧
    (11 * 1454 < 16 * 1000) ∧
    (3 * 3 < 4 * 4) ∧
    (16 * 1000 < 11 * 1455) :=
  ⟨Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl,
   Nat.le_of_ble_eq_true rfl⟩
