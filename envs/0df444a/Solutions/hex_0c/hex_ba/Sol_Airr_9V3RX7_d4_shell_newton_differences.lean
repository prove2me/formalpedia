-- Prove2me | solution 1 for Airr_9V3RX7.d4_shell_newton_differences
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:20:59.062948+00:00
-- url     : https://prove2.me/submissions/af983bb0-3d88-436b-84b4-78e8e6d8c669

theorem solution :
    (32 * 1 * (2 * 1 * 1 + 1) = 96) ∧
    (32 * 2 * (2 * 2 * 2 + 1) = 576) ∧
    (32 * 3 * (2 * 3 * 3 + 1) = 1824) ∧
    (32 * 4 * (2 * 4 * 4 + 1) = 4224) ∧
    (576 - 96 = 3 * 160 ∧ 1824 - 576 = 3 * 416 ∧ 4224 - 1824 = 3 * 800) ∧
    (416 - 160 = 256 ∧ 800 - 416 = 384 ∧ 384 - 256 = 128) := by
  decide
