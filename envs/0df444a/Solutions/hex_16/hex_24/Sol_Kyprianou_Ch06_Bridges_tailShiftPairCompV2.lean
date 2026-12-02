-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftPairCompV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:04:01.00008+00:00
-- url     : https://prove2.me/submissions/6160a5ae-60e0-41a6-b5e2-2e210df9e603

import Mathlib.Data.NNReal.Defs
open scoped NNReal

theorem solution {beta : Type} (a : NNReal × beta) (s t : NNReal) :
    (((a.1 - s) - t, a.2) : NNReal × beta) = ((a.1 - (s + t), a.2) : NNReal × beta) := by
  rw [tsub_tsub]
