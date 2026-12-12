-- Prove2me | solution 1 for ImmanantMatching.twoCol_M2_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:54:47.831872+00:00
-- url     : https://prove2.me/submissions/fb98a53a-09aa-4a61-9700-42e856e0b59e

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Mathlib

open ImmanantMatching

theorem solution (n : Int) (_hn : n ≥ 4) :
    (n - 4) ^ 2 * (n - 3) ≥ n * ((n - 6) ^ 2 + (n - 4)) ↔ n ≥ 6 := by
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
