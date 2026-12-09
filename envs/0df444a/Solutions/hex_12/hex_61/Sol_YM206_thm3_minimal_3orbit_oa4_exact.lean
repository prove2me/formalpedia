-- Prove2me | solution 1 for YM206.thm3_minimal_3orbit_oa4_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:23:57.812045+00:00
-- url     : https://prove2.me/submissions/71339359-a579-4f83-999c-2c9fb9e29fc1

theorem solution :
    -- c0 = (704*1 - 96*6 + 7*16) / 240 = 240 / 240 = 1
    (704 * 1 + 7 * 16 = 96 * 6 + 240) ∧
    -- c2 = (704*(-1/18) - 96*(-2/3) + 7*(-32/9)) / 240 = 0 (multiply by 18)
    (704 * 1 + 7 * 64 = 96 * 12) ∧
    -- c4_ax = (704*(1/720) - 96*(13/360) + 7*(16/45)) / 240 = 0 (multiply by 720)
    (704 * 1 + 7 * 256 = 96 * 26) ∧
    -- c4_dg2 = (704*(1/576) - 96*(13/288) + 7*(4/9)) / 240 = 0 (multiply by 576)
    (704 * 1 + 7 * 256 = 96 * 26) ∧
    -- g_opt = (44/15)*12 + (7/240)*48 = 176/5 + 7/5 = 183/5 (36.6)
    (44 * 12 * 16 + 7 * 48 = 183 * 48) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
