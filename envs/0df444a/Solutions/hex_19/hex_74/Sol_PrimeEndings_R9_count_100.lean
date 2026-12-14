-- Prove2me | solution 1 for PrimeEndings.R9_count_100
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:35:32.962292+00:00
-- url     : https://prove2.me/submissions/41d753a8-ebe4-4ad4-b729-65b3d89ea519

import Mathlib
set_option autoImplicit false

theorem solution : Nat.primeCounting 100 = 25 := by
  decide +kernel
