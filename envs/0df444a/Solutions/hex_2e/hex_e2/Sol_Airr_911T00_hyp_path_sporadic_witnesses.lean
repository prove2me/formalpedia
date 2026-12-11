-- Prove2me | solution 1 for Airr_911T00.hyp_path_sporadic_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:46:33.692739+00:00
-- url     : https://prove2.me/submissions/2e22fd2b-1896-445d-8570-3e715be043ee

import Mathlib.Tactic

theorem solution :
    (4 * (2 * 2 - 3) = 2 * (2 * 2 - 2)) ∧
    (4 * (2 - 2) = 0) ∧
    (8 * (3 - 2) * 7 = 8 * (3 * 3 - 2)) ∧
    (32 * (4 - 4) = 0) := by norm_num
