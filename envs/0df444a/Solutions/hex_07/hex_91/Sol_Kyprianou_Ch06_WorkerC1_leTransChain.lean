-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.leTransChain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:42:58.312244+00:00
-- url     : https://prove2.me/submissions/a32850e7-bcca-4f5f-9411-81192af496c2

import Mathlib
set_option autoImplicit false
theorem solution (a b c : Real) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  le_trans hab hbc
