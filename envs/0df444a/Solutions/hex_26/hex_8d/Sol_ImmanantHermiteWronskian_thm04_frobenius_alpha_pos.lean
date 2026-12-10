-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm04_frobenius_alpha_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:32:54.000091+00:00
-- url     : https://prove2.me/submissions/c3020a66-389f-4212-a37a-d1d39cc64ca9

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (d r : Nat) : 0 < (frobAlpha d r).num := by
  induction r with
  | zero =>
    dsimp [frobAlpha]
    omega
  | succ r ih =>
    dsimp [frobAlpha]
    exact ih
