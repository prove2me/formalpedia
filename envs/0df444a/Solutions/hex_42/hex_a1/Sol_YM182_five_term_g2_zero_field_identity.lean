-- Prove2me | solution 1 for YM182.five_term_g2_zero_field_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:30:35.476349+00:00
-- url     : https://prove2.me/submissions/f5b62354-616e-4b5c-850c-aaf9ce1cd1fc

theorem solution :
    (3 + 2 + 1 = 6) ∧
    (4 - 1 = 3) ∧
    (3 * 1 = 3) := by
  refine ⟨by decide, by decide, by decide⟩
