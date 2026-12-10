-- Prove2me | solution 1 for YM187.d4_color0_block_incidence_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:32:32.181795+00:00
-- url     : https://prove2.me/submissions/223266e2-0caf-4a9f-8211-2cb60b78d9c1

theorem solution :
    -- 1-link: 8 stars * (1 same + 14 diff) = 8 same + 112 diff
    (8 * 1 = 8) ∧ (8 * 14 = 112) ∧
    -- B_16: internal (4 same, 29 diff) + external (4 same, 47 raw diff + 9*(4 diff from (4,2))) = (8, 112)
    (4 + 4 = 8) ∧ (29 + 47 + 9 * 4 = 112) ∧
    -- W_v16: internal (4 same, 28 diff) + external (4 same, 28 raw diff + 28*(2 diff from (2,1))) = (8, 112)
    (28 + 28 + 28 * 2 = 112) ∧
    -- Strict internal-degree reduction of W_v16 vs B_16: 28 < 29
    (28 < 29) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩
