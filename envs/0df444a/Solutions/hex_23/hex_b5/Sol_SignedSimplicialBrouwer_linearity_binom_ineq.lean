-- Prove2me | solution 1 for SignedSimplicialBrouwer.linearity_binom_ineq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:56:00.043022+00:00
-- url     : https://prove2.me/submissions/8b48015d-8466-4c5f-be70-a7f427aafa05

theorem solution (c : Int) (hc : 0 ≤ c) :
    2 * (c - 1) ≤ c * (c - 1) := by
  have hid : c * (c - 1) - 2 * (c - 1) = (c - 2) * (c - 1) := by grind
  have hcase : 0 ≤ (c - 2) * (c - 1) := by
    by_cases h1 : c = 0
    · subst h1; decide
    · by_cases h2 : c = 1
      · subst h2; decide
      · exact Int.mul_nonneg (by omega) (by omega)
  omega
