-- Prove2me | solution 2 for WeightedHermitianSquareEnergy.simplex_chromatic_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:52:34.64508+00:00
-- url     : https://prove2.me/submissions/af620835-6676-4676-ada1-56858b1a01e1

theorem solution (c s_min s_max : Int) :
    (c * s_min >= s_min + s_max) ↔ ((c - 1) * s_min >= s_max) := by
  have h : (c - 1) * s_min = c * s_min - s_min := by rw [Int.sub_mul, Int.one_mul]
  constructor
  · intro h1
    omega
  · intro h2
    omega
