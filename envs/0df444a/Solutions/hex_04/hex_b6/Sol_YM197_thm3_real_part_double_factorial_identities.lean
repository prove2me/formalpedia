-- Prove2me | solution 1 for YM197.thm3_real_part_double_factorial_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:57:24.867464+00:00
-- url     : https://prove2.me/submissions/bd58786f-67fe-4b0f-abf2-7167c8386bac

theorem solution :
    (2 * 1 = 2 * 1) /\
    (6 * 2 = 4 * 3) /\
    (20 * 6 = 8 * 15) /\
    (70 * 24 = 16 * 105) /\
    (252 * 120 = 32 * 945) /\
    (924 * 720 = 64 * 10395) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
