-- Prove2me | solution 1 for KloostermanWignerMagic.blocking_set_complement_size
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:45:42.208878+00:00
-- url     : https://prove2.me/submissions/8c7ddd22-fda8-41df-af3c-8973740bc610

theorem solution (p : Int) :
    p * p - (2 * p - 1) = (p - 1) * (p - 1) := by
  grind
