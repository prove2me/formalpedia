-- Prove2me | solution 1 for Airr_9ECAY2.thm4_constant_link_weight_and_v24_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:53:57.512717+00:00
-- url     : https://prove2.me/submissions/3005fae9-dea9-4061-b8e0-d266917dee9b

theorem solution :
    (8 * (12 - 3 * 0) + 24 * 0 = 96) ∧
    (8 * (12 - 3 * 1) + 24 * 1 = 96) ∧
    (8 * (12 - 3 * 2) + 24 * 2 = 96) ∧
    (8 * (12 - 3 * 3) + 24 * 3 = 96) ∧
    (8 * (12 - 3 * 4) + 24 * 4 = 96) ∧
    (8 : Nat) + 8 = 16 ∧
    (24 : Nat) + 48 = 72 ∧
    (24 : Nat) = 3 * 8 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
