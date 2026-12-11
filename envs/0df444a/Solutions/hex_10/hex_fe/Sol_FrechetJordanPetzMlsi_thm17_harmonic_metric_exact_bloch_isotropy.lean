-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm17_harmonic_metric_exact_bloch_isotropy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:39:57.024119+00:00
-- url     : https://prove2.me/submissions/17d77501-b6b2-420d-a571-742b18e1f25f

theorem solution (D R : Int) :
    2 * (D + R) * (D - R) * D = (D + R + (D - R)) * (D * D - R * R) := by
  grind
