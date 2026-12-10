-- Prove2me | solution 1 for Airr_8Y0B2W.isoperimetric_filling_and_table_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:26:29.233463+00:00
-- url     : https://prove2.me/submissions/054084c3-44cb-4b36-9609-bb154f6f1e0c

theorem solution :
    -- Z4 cyclic-reduction A_max(l) = l*(l-2)/8 at l=4,6,8: 1, 3, 6
    -- D4 cyclic-reduction A_max(l) = l^2 - 3*l + 2 - (l%2) at l=3,5,6: 1, 11, 20
    -- Table row count: 8 + 8 + 8 = 24
    (4 * 2 / 8 = 1) ∧ (6 * 4 / 8 = 3) ∧ (8 * 6 / 8 = 6) ∧
    (3 * 3 - 3 * 3 + 2 - 1 = 1) ∧ (5 * 5 - 3 * 5 + 2 - 1 = 11) ∧ (6 * 6 - 3 * 6 + 2 = 20) ∧
    (8 + 8 + 8 = 24) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
