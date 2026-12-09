-- Prove2me | solution 1 for ProperDelayMajorization.GInt.normSq_conj
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:14:59.554105+00:00
-- url     : https://prove2.me/submissions/f432d034-a84b-40e1-9263-3ebea721e56a

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (z : GInt) : z.conj.normSq = z.normSq := by
  dsimp only [conj, normSq]
  rw [Int.neg_mul_neg]
