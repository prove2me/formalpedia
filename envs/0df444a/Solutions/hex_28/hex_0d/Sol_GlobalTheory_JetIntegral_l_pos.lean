-- Prove2me | solution 1 for GlobalTheory.JetIntegral.l_pos
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:14:33.209829+00:00
-- url     : https://prove2.me/submissions/53315321-db8e-4415-8548-63bc27281364

import Mathlib

theorem solution {l : ℕ} [Fact l.Prime] : (0 : ℝ) < l :=
  Nat.cast_pos.mpr (Fact.out : l.Prime).pos
