-- Prove2me | solution 1 for YM178Core.d4_incidences_and_binomial_sums
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:35:11.787391+00:00
-- url     : https://prove2.me/submissions/7b823c63-4204-423c-b57b-515ab0ee3f51

theorem solution :
    (8 * 1 + 8 * 14 = 120)
    ∧ (1 + 7 + 21 + 35 + 35 + 21 + 7 + 1 = 128)
    ∧ (1 + 6 + 15 + 20 + 15 + 6 + 1 = 64)
    ∧ (14 * 8 = 112) := by
  refine ⟨rfl, rfl, rfl, rfl⟩
