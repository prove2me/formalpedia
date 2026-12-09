-- Prove2me | solution 1 for YM193Core.thm3_su3_bbg_leading_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:52:23.567152+00:00
-- url     : https://prove2.me/submissions/bdb0d729-cb4f-4111-a118-7a623a87486b

theorem solution :
    (2 * 2 = (2 * 1 * 1) * (2 * 1 * 1))
    ∧ (3 * (2 * 6) = (6 * 1 * 1) * (6 * 1 * 1))
    ∧ (6 * (2 * 2) = (2 * 1 * 1) * (6 * 2 * 1))
    ∧ (24 * (2 * 6) = (6 * 1 * 1) * (24 * 2 * 1)) :=
  ⟨rfl, rfl, rfl, rfl⟩
