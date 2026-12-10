-- Prove2me | solution 1 for Airr_9ZN8EY.split_basepoint_and_commutator_amgm_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:37:00.900099+00:00
-- url     : https://prove2.me/submissions/c98c2ff0-18aa-491c-a333-3d3c2615dfbf

theorem solution :
    -- L=3: c = (1,3,1), sum c^2 = 11, sum c = 5, max((3-2)*c + 5) = 8
    -- L=4: c = (1,3,3,1), sum c^2 = 20, sum c = 8, max((4-2)*c + 8) = 14
    -- L=6: c = (1,3,5,5,3,1), sum c^2 = 70
    (1 * 1 + 3 * 3 + 1 * 1 = 11) ∧ (1 + 3 + 1 = 5) ∧ (1 * 3 + 5 = 8) ∧
    (1 * 1 + 3 * 3 + 3 * 3 + 1 * 1 = 20) ∧ (1 + 3 + 3 + 1 = 8) ∧ (2 * 3 + 8 = 14) ∧
    (2 * (1 * 1 + 3 * 3 + 5 * 5) = 70) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
