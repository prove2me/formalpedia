-- Prove2me | solution 1 for SignedSimplicialBrouwer.cone_brouwer_k2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:55:43.29938+00:00
-- url     : https://prove2.me/submissions/dfadefc9-1cd7-443b-b381-a21bc1fabe77

theorem solution (r : Int) :
    2 * (2 + 2 * r - 1) = 2 * (2 * r + 1) := by
  grind
