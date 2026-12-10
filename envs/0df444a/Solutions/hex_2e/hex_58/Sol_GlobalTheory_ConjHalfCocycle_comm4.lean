-- Prove2me | solution 1 for GlobalTheory.ConjHalfCocycle.comm4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:50:18.685927+00:00
-- url     : https://prove2.me/submissions/310d4eb6-8c3f-4e94-aedb-c749a72394da

import Mathlib

theorem solution {R : Type} [CommRing R] (c a h H : R) : c * (a * h * H) = c * a * H * h := by
  ring
